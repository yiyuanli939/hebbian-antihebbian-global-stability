#!/usr/bin/env python3
"""Build and recheck a declaration-level slice of the assembled Hebbian proof.

Example:
  python3 experiments/compact_hebbian_lean.py HebbianCertifiedEndpoint \
    --keep HebbianCertifiedEndpoint.official_endpoint --out /tmp/Endpoint.lean

For the full theorem, pass --final Namespace.theorem instead of --keep.
Only the intermediate inspection file contains the Lean environment query.
The output consists of original Lean declarations with their original proofs.
"""
import argparse
from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import claude_assemble as assembly


INSPECT = """
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.map₂ do
    let pos := (← findDeclarationRanges? name).map (·.range.pos.line)
    let deps := info.getUsedConstantsAsSet.toList.filter fun n => env.constants.map₂.contains n
    IO.println s!"LOCALREF {pos.getD 0} {name} {String.intercalate " " (deps.map toString)}"
"""
DECL = re.compile(
    r"^(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\b"
)
TOKEN = re.compile(r"[\w'!?]+(?:\.[\w'!?]+)*")


def lean(source, path):
    path.write_text(source, encoding="utf-8")
    lake = Path.home() / ".elan/bin/lake"
    command = [str(lake) if lake.exists() else "lake", "env", "lean", "-j", "2",
               "-DautoImplicit=false", "-DwarningAsError=true", str(path)]
    result = subprocess.run(command, cwd=assembly.ROOT / ".oma/formal-conjectures",
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print("\n".join(s for s in result.stdout.splitlines() if not s.startswith("LOCALREF ")),
              file=sys.stderr)
        raise SystemExit(result.returncode)
    return result.stdout


def commands(source):
    """The assembler emits left-aligned commands; scoped prefixes belong to the next command."""
    lines = source.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.strip() and not line[0].isspace()
              and not line.startswith(("termination_by", "decreasing_by", "|"))]
    blocks = []
    for i, start in enumerate(starts):
        end = starts[i + 1] if i + 1 < len(starts) else len(lines)
        body = "".join(lines[start:end]).rstrip()
        if blocks and (blocks[-1][1].endswith(" in") or
                       re.fullmatch(r"@\[[^\]]+\]", blocks[-1][1])):
            prev, prefix = blocks.pop()
            blocks.append((prev, prefix + "\n" + body))
        else:
            blocks.append((start + 1, body))
    return blocks


def trim(source, report, targets):
    blocks = commands(source)
    starts = [i for i, _ in blocks]
    declarations = {i for i, (_, body) in enumerate(blocks)
                    if any(DECL.match(line) for line in body.splitlines())}
    names = defaultdict(set)
    graph = {}
    owner = {}
    for line in report.splitlines():
        if not line.startswith("LOCALREF "):
            continue
        _, pos, name, *deps = line.split()
        graph[name] = deps
        if int(pos):
            i = bisect_right(starts, int(pos)) - 1
            if i in declarations:
                owner[name] = i
                names[i].add(name)
    if set(targets) - owner.keys():
        raise ValueError(f"Missing target declarations: {set(targets) - owner.keys()}")

    # In proof source, an explicit lemma may be needed to elaborate a tactic
    # even if its constant disappears from the resulting kernel term.
    lookup = defaultdict(set)
    private_prefix = re.compile(r"^_private\..*?\.\d+\.")
    for name, i in owner.items():
        canonical = private_prefix.sub("", name)
        lookup[canonical].add(i)

    # Carry original namespace/section context even through an unused module.
    # Context can explicitly open a local name or bind a variable with a local type.
    visible = []
    scopes = [("", set())]
    for _, body in blocks:
        if body.startswith("namespace "):
            child = body.split()[1]
            prefix, opened = scopes[-1]
            scopes.append((".".join(filter(None, [prefix, child])), opened.copy()))
        elif body == "section" or body.startswith(("section ", "noncomputable section")):
            scopes.append((scopes[-1][0], scopes[-1][1].copy()))
        elif body == "end" or body.startswith("end "):
            if len(scopes) > 1:
                scopes.pop()
        elif body.startswith("open ") and not body.splitlines()[0].endswith(" in"):
            scopes[-1][1].update(TOKEN.findall(body.split("(", 1)[0])[1:])
        visible.append((scopes[-1][0], scopes[-1][1].copy()))

    @lru_cache(maxsize=None)
    def explicit(i):
        current, opened = visible[i]
        out = set()
        for token in set(TOKEN.findall(blocks[i][1])):
            out.update(lookup.get(token, ()))
            for scope in {current} | opened:
                out.update(lookup.get(f"{scope}.{token}", ()))
        return out

    queue = list(targets)
    kept = set()
    seen = set()

    def keep(i):
        if i not in kept:
            kept.add(i)
            queue.extend(names[i])

    for i, (_, body) in enumerate(blocks):
        if i not in declarations:
            if body.startswith(("variable ", "open ", "include ", "omit ")):
                for dep in explicit(i):
                    keep(dep)
        elif "@[simp]" in body[:60] or re.match(r"^(?:noncomputable )?instance\b", body):
            keep(i)

    while queue:
        name = queue.pop()
        if name in seen:
            continue
        seen.add(name)
        queue.extend(graph.get(name, ()))
        if name in owner:
            keep(owner[name])
            for dep in explicit(owner[name]):
                keep(dep)

    text = "\n".join(b for i, (_, b) in enumerate(blocks) if i not in declarations or i in kept)
    return text + "\n", len(kept), len(declarations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--keep", action="append", default=[], metavar="DECL")
    parser.add_argument("--final", metavar="DECL", help="append and verify the official OMA.solution")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    targets = args.keep + (["OMA.solution"] if args.final else [])
    if not targets:
        parser.error("one or more --keep targets, or --final, are required")
    source, _ = assembly.assemble_text(args.modules, final=args.final)
    with tempfile.TemporaryDirectory(prefix="hebbian-slice-") as tmp:
        tmp = Path(tmp)
        report = lean(source + INSPECT, tmp / "Inspect.lean")
        result, kept, total = trim(source, report, targets)
        checks = "".join(f"#print axioms {name}\n" for name in targets)
        if args.final:
            checks += f"example : type_of% @_root_.{assembly.TARGET} := _root_.OMA.solution\n"
        audit = lean(result + checks, tmp / "Verify.lean")
        approved = {"propext", "Classical.choice", "Quot.sound"}
        for name in targets:
            row = re.search(re.escape(f"'{name}' depends on axioms:") + r"\s*\[([^\]]*)\]", audit)
            if not row:
                if f"'{name}' does not depend on any axioms" in audit:
                    continue
                raise ValueError(f"missing axiom audit for {name}")
            extra = {s.strip() for s in row[1].split(",") if s.strip()} - approved
            if extra:
                raise ValueError(f"additional axioms for {name}: {extra}")
        if args.final:
            verdict = assembly.run_lint(result)
            if not verdict.get("ok"):
                raise ValueError(f"official lint rejected the candidate: {verdict}")
        args.out.write_text(result, encoding="utf-8")
        print(audit.strip())
        print(f"{kept}/{total} declarations, {len(result.encode())}/{assembly.CAP_BYTES} bytes")


if __name__ == "__main__":
    main()
