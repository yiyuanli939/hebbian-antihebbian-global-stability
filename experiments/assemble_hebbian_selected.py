#!/usr/bin/env python3
"""Assemble selected proved declarations for the Hebbian submission.

Use --root MODULE:DECL for each requested theorem. Without --final no OMA
solution is claimed. --objects DIR may be repeated for prebuilt project
modules. Alternatively --build-objects DIR compiles the local import closure
from source with the pinned toolchain. For a finished proof use --final DECL
--check --lint; this utility never edits the official file by default.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import subprocess
import tempfile

import claude_assemble as assembly

FC = assembly.ROOT / ".oma/formal-conjectures"
WORD = re.compile(r"[^\W\d]\w*'*", re.UNICODE)
THM = re.compile(r"^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s{(:]+)")
WRAPPER = re.compile(r"^(?:set_option\b.*|(?:include|omit)\b.*)\s+in\s*$")
DRIVER = """
open Lean
run_cmd do
  let env ← getEnv
  let mods : Array String := __MODULES__
  let selected := fun (s : Name) => ((env.getModuleIdxFor? s).map
    (fun ix => mods.contains (env.header.moduleNames[ix.toNat]!).toString)).getD false
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if !mods.contains mod.toString then continue
    for decl in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? decl | continue
      let span := (← findDeclarationRanges? decl).map (fun r =>
        [r.range.pos.line,r.range.pos.column,r.range.endPos.line,r.range.endPos.column,
         r.selectionRange.pos.line])
      let deps := ci.getUsedConstantsAsSet.toList.filter selected
      IO.println ("ROW " ++ (toJson
        (mod.toString,decl.toString,span,deps.map Name.toString)).compress)
"""


def run(cmd, env, *, capture=False):
    proc = subprocess.run(cmd, cwd=FC, env=env, text=True,
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode:
        if proc.stdout:
            print("\n".join(x for x in proc.stdout.splitlines() if not x.startswith("ROW ")))
        proc.check_returncode()
    return proc


def select(rows, modules, explicit):
    """Discard only whole named theorem commands. Keep all definitions,
    instance declarations, attributes, and all namespace/section context.
    In addition to proof-term dependencies retain explicit tactic references.
    A range that cannot be validated against current source is never deleted.
    """
    sources = {m: assembly.read_module(m).splitlines(keepends=True) for m in modules}
    records, removable, owners = {}, {}, {}
    aliases = collections.defaultdict(set)
    for mod, (name, (span, deps)) in rows:
        records[name] = deps
        if not span:
            continue
        first, column, last, endcol, named = span
        lines = sources[mod]
        if not (column == 0 and 1 <= first <= named <= last <= len(lines)):
            continue
        head = THM.match(lines[named - 1])
        if not head or name.split(".")[-1] != head[1].split(".")[-1]:
            continue
        if assembly.strip_comments(lines[last - 1][endcol:]).strip():
            continue
        # Keep attributes, including simp declarations used by other tactics.
        lead = assembly.strip_comments("".join(lines[first - 1:named - 1])).strip()
        if lead:
            continue
        start = first - 1
        while start and WRAPPER.fullmatch(lines[start - 1].strip()):
            start -= 1
        if start and (lines[start - 1].lstrip().startswith("@[")
                      or lines[start - 1].rstrip().endswith(" in")):
            continue
        removable[name] = (mod, start, last)
        aliases[name.split(".")[-1]].add(name)
    for name in records:
        candidate = name
        while candidate and candidate not in removable:
            candidate = candidate.rpartition(".")[0]
        if candidate:
            owners[name] = candidate

    skeleton = {m: list(lines) for m, lines in sources.items()}
    for mod, start, stop in removable.values():
        skeleton[mod][start:stop] = [""] * (stop - start)

    pending = list(explicit) + [n for n in records if n not in owners]
    if set(explicit) - records.keys():
        raise SystemExit(f"unresolved root declarations: {set(explicit) - records.keys()}")
    def add_lex(text):
        code = assembly.strip_comments(text)
        # Diagnostic commands are not carried into the submission.
        code = "\n".join(x for x in code.splitlines() if not assembly.HASH_COMMAND.match(x))
        for token in set(WORD.findall(code)):
            pending.extend(aliases.get(token, ()))

    for lines in skeleton.values():
        add_lex("".join(lines))
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        pending.extend(records.get(name, ()))
        owner = owners.get(name)
        if owner and owner != name:
            pending.append(owner)
        elif name in removable:
            mod, start, stop = removable[name]
            add_lex("".join(sources[mod][start:stop]))
    for name in visited & removable.keys():
        mod, start, stop = removable[name]
        skeleton[mod][start:stop] = sources[mod][start:stop]
    bodies = []
    for mod in modules:
        clean = assembly.strip_comments("".join(skeleton[mod]))
        clean = "\n".join(x.rstrip() for x in clean.splitlines()
                          if not re.match(r"\s*import\b", x) and not assembly.HASH_COMMAND.match(x))
        bodies.append(re.sub(r"\n{3,}", "\n\n", clean).strip())
    return bodies, len(removable.keys() - visited)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", action="append", required=True, metavar="MODULE:DECL")
    ap.add_argument("--prebuilt-root", action="append", metavar="MODULE",
                    help="prune only this prebuilt branch, retaining unindexed modules verbatim")
    ap.add_argument("--objects", action="append", type=pathlib.Path, default=[])
    ap.add_argument("--build-objects", type=pathlib.Path)
    ap.add_argument("--out", type=pathlib.Path, required=True)
    ap.add_argument("--final", help="append OMA.solution using exactly this selected declaration")
    ap.add_argument("--check", action="store_true", help="compile standalone then audit axiom lists")
    ap.add_argument("--lint", action="store_true", help="run the unchanged upstream proof-file linter")
    args = ap.parse_args()
    try:
        roots, decls = zip(*(s.split(":", 1) for s in args.root), strict=True)
    except ValueError:
        ap.error("each --root must be MODULE:DECL")
    if args.final and args.final not in decls:
        ap.error("--final must be one of the selected declarations")
    out = args.out.resolve()
    if not args.final and out.is_relative_to(assembly.ROOT / "proofs"):
        ap.error("a partial assembly cannot be written to the official proof directory")
    modules = assembly.closure(roots)
    indexed_roots = args.prebuilt_root or roots
    indexed = assembly.closure(indexed_roots)
    if set(indexed) - set(modules):
        ap.error("prebuilt branch must be in requested root closure")
    env = os.environ.copy()
    env["PATH"] = str(pathlib.Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    package_path = run(["lake", "env", "printenv", "LEAN_PATH"], env, capture=True).stdout.strip()
    clean_env = env | {"LEAN_PATH": package_path}
    object_dirs = [p.resolve() for p in args.objects]
    if args.build_objects:
        obj = args.build_objects.resolve()
        obj.mkdir(parents=True, exist_ok=True)
        object_dirs.insert(0, obj)
    local_env = env | {"LEAN_PATH": os.pathsep.join([*(str(p) for p in object_dirs), package_path])}
    opts = ["lean", "-j", "1", "-DautoImplicit=false", "-DwarningAsError=true"]
    if args.build_objects:
        for module in modules:
            run(opts + ["--root", str(assembly.EXP), "-o", str(obj / (module + ".olean")),
                        str(assembly.module_path(module))], local_env)
    with tempfile.TemporaryDirectory(prefix="heb-select-") as path:
        temp = pathlib.Path(path)
        driver = temp / "Graph.lean"
        driver.write_text("import Lean\n" + "".join("import " + m + "\n" for m in dict.fromkeys(indexed_roots))
                          + DRIVER.replace("__MODULES__", "#" + json.dumps(indexed)))
        report = run(["lean", "-j", "1", str(driver)], local_env, capture=True).stdout
        rows = [json.loads(line[4:]) for line in report.splitlines() if line.startswith("ROW ")]
        bodies, removed = select(rows, modules, [n for m,n in zip(roots,decls) if m in indexed])
        parts = ["import " + assembly.STATEMENT_IMPORT, ""]
        for body in bodies:
            parts.extend(["section", body, "end", ""])
        if args.final:
            parts.append("theorem OMA.solution : type_of% @" + assembly.TARGET + " :=\n  " + args.final)
        text = "\n".join(parts) + "\n"
        out.write_text(text)
        size = len(text.encode())
        print(f"{len(modules)} modules, removed {removed} unused theorem commands, {size} bytes "
              f"({assembly.CAP_BYTES-size:+d} bytes available)", flush=True)
        if args.lint:
            result = assembly.run_lint(text)
            print(json.dumps(result, ensure_ascii=False), flush=True)
            if not result["ok"]:
                raise SystemExit("upstream lint rejected the assembly")
        if args.check:
            # Full standalone compilation in the normal pinned package environment.
            probe = temp / "Standalone.lean"
            names = list(decls) + (["OMA.solution"] if args.final else [])
            probe.write_text(text + "\n".join("#print axioms " + n for n in names) + "\n")
            result = run(opts + [str(probe)], clean_env, capture=True).stdout
            print(result.rstrip(), flush=True)
            for n in names:
                match = re.search(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]", result)
                allowed = {"propext", "Classical.choice", "Quot.sound"}
                if not match and f"'{n}' does not depend on any axioms" not in result:
                    raise SystemExit("missing axiom audit for " + n)
                if match and {x.strip() for x in match[1].split(",")} - allowed:
                    raise SystemExit("unexpected axioms for " + n)


if __name__ == "__main__":
    main()
