#!/usr/bin/env python3
"""
claude_assemble.py: audit and assemble experiments/*.lean into ONE platform-conformant file.

The platform accepts proofs/<id>.lean only as a single file whose first line imports the
statement module, with no other project import, no banned token, no double quote, and at
most 512 KiB of raw bytes (tools/lint.py).  The working proof here is split over many
modules that import one another.  This tool

  audit     lints every module with the same rules as tools/lint.py and lists what would
            be rejected once the module is pasted into the submission;
  closure   prints the local import closure of the given root modules in dependency order,
            with comment-stripped sizes and the total against the cap;
  assemble  writes the single file: the statement import, then every module of the closure
            (project imports and #-commands removed, comments stripped, each module wrapped
            in an anonymous section so that its top-level `open` and `variable` do not
            leak), then one closing declaration.

Examples (run from anywhere; paths are relative to this file):

  python3 claude_assemble.py audit
  python3 claude_assemble.py closure HebbianInteriorConclusion ClaudeHebbianBridges
  python3 claude_assemble.py assemble ClaudeHebbianBridges --out /tmp/x.lean \\
      --closing 'example : ClaudeHebbianEndgame.Persistence → ClaudeHebbianBridges.InteriorConvergenceWeak → ClaudeHebbianBridges.SaddleAvoidanceSpan → type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := ClaudeHebbianBridges.main_of_weak_parts'
  python3 claude_assemble.py assemble FinalModule --final FinalModule.the_theorem --out ../open-math-agents/proofs/<id>.lean

  python3 claude_assemble.py prune <assembled.lean> <needed.txt> --out <pruned.lean>

`prune` removes every `theorem`/`lemma` of an assembled file whose name is not in `needed.txt`,
the list of constants the closing theorem actually depends on.  That list comes from Lean
itself (see ClaudeAssemblyNotes.md, section on pruning: compile the assembled file to an
.olean and run the small script that walks the proof terms).  Definitions, instances,
structures, `open`, `variable` and namespaces are always kept; the result must be recompiled.

`--final T` appends `theorem OMA.solution : type_of% @<target> := T`, the form the checker
requires.  `--closing` appends arbitrary text instead (for dry runs before the proof exists).
`--lint` runs tools/lint.py on the result inside a temporary copy of the repository layout.
"""
import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

EXP = pathlib.Path(__file__).resolve().parent
ROOT = EXP.parent / "open-math-agents"
PROBLEM = "aist-hebbian-antihebbian-global-stability"
STATEMENT_IMPORT = "OMAStatements.S_aist_hebbian_antihebbian_global_stability"
TARGET = "OMA.S_aist_hebbian_antihebbian_global_stability.main"
CAP_BYTES = 512 * 1024

# Copied from tools/lint.py (rules shared by every file), 2026-12-01.
BANNED = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
    r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b", r"\brun_cmd\b",
    r"\brun_tac\b", r"\brun_elab\b", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+", r"\bmeta\b", r"\bIO\b",
    r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
    r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
    r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
    r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
]
HASH_COMMAND = re.compile(r"^\s*#[A-Za-z_]\w*")
ALLOWED_OPTIONS = ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize")


def strip_comments(s):
    """Same scanner as tools/lint.py: guillemet identifiers and string literals are copied verbatim."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i] == "«":
            j = s.find("»", i + 1)
            if j < 0:
                return "".join(res)
            res.append(s[i:j + 1]); i = j + 1; continue
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                return "".join(res)
            res.append(s[i:j + 1]); i = j + 1; continue
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and s.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth == 0:
            res.append(s[i])
        i += 1
    return "".join(res)


def module_path(name):
    return EXP / (name + ".lean")


def read_module(name):
    return module_path(name).read_text(encoding="utf-8")


def imports_of(code):
    return re.findall(r"^\s*import\s+(\S+)", code, re.M)


def local_imports(name):
    return [m for m in imports_of(strip_comments(read_module(name))) if module_path(m).exists()]


def closure(roots):
    """Local import closure in dependency order (imports first)."""
    order, seen, stack = [], set(), set()

    def visit(m):
        if m in seen:
            return
        if m in stack:
            raise SystemExit(f"import cycle through {m}")
        if not module_path(m).exists():
            raise SystemExit(f"no such module: {m}")
        stack.add(m)
        for d in local_imports(m):
            visit(d)
        stack.discard(m)
        seen.add(m)
        order.append(m)

    for r in roots:
        visit(r)
    return order


def body_for_assembly(name):
    """Comment-stripped module text without imports and without #-commands."""
    code = strip_comments(read_module(name))
    kept = []
    for line in code.splitlines():
        if re.match(r"\s*import\b", line) or HASH_COMMAND.match(line):
            continue
        kept.append(line.rstrip())
    text = "\n".join(kept)
    text = re.sub(r"\n{3,}", "\n\n", text).strip("\n")
    return text


def lint_module(name):
    """Problems this module would cause inside the single submission file."""
    raw = read_module(name)
    code = strip_comments(raw)
    body = body_for_assembly(name)
    errs, warns = [], []
    if '"' in body:
        errs.append("double-quote character")
    for pat in BANNED:
        m = re.search(pat, body)
        if m:
            errs.append(f"forbidden token {m.group(0)!r}")
    for m in re.finditer(r"@\[([^\]]*)\]", body):
        if m.group(1).strip() not in ("simp", "local simp"):
            errs.append(f"attribute @[{m.group(1)}]")
    for m in re.finditer(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?", body):
        if m.group(1) not in ALLOWED_OPTIONS or not m.group(2).isdigit() or not m.group(3):
            errs.append(f"set_option {m.group(1)} {m.group(2)}")
    for imp in imports_of(code):
        if module_path(imp).exists() or imp == STATEMENT_IMPORT:
            continue
        if not re.fullmatch(r"Mathlib(\.[A-Za-z0-9_]+)*", imp):
            errs.append(f"import {imp} is neither Mathlib, the statement, nor a local module")
    d = re.escape(TARGET)
    if re.search(r"(?<![\w.])" + d + r"(?![\w.])", re.sub(r"type_of%\s*@" + d, "", body)):
        errs.append("uses the upstream declaration itself (only `type_of% @...main` is allowed)")
    if re.search(r"\bOMA\.(solution|disproof)\b", body):
        errs.append("mentions OMA.solution / OMA.disproof (reserved for the closing theorem)")
    # hazards of concatenation (not lint errors)
    depth = 0
    root_decls = []
    for line in body.splitlines():
        if re.match(r"\s*namespace\b", line):
            depth += 1
        elif re.match(r"\s*end\s+\S", line) and depth:
            depth -= 1
        elif depth == 0:
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                         r"(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([^\s:({\[]+)", line)
            if m and not m.group(2).startswith("OMA."):
                root_decls.append(m.group(2))
    if root_decls:
        warns.append(f"{len(root_decls)} declarations outside any namespace (e.g. {', '.join(root_decls[:3])})")
    if not re.search(r"^\s*import\s+" + re.escape(STATEMENT_IMPORT) + r"\s*$", code, re.M) and not local_imports(name):
        warns.append("imports only Mathlib modules: was compiled against a smaller environment than the submission")
    return errs, warns, len(body.encode("utf-8")), len(raw.encode("utf-8"))


def cmd_audit(args):
    names = sorted(p.stem for p in EXP.glob("*.lean")) if not args.modules else closure(args.modules)
    bad = 0
    total = 0
    rows = []
    for nme in names:
        errs, warns, size, raw = lint_module(nme)
        total += size
        if errs:
            bad += 1
        rows.append((nme, size, errs, warns))
    for nme, size, errs, warns in rows:
        if errs or (args.verbose and warns):
            print(f"{nme}  ({size / 1024:.1f} KiB stripped)")
            for e in sorted(set(errs)):
                print(f"    REJECT  {e}")
            if args.verbose:
                for w in warns:
                    print(f"    note    {w}")
    # namespace reuse across modules
    ns = {}
    for nme in names:
        for m in re.finditer(r"^\s*namespace\s+(\S+)", strip_comments(read_module(nme)), re.M):
            ns.setdefault(m.group(1), set()).add(nme)
    shared = {k: sorted(v) for k, v in ns.items() if len(v) > 1}
    if shared:
        print("namespaces opened by more than one module (name clashes are possible):")
        for k, v in sorted(shared.items()):
            print(f"    {k}: {', '.join(v)}")
    print(f"\n{len(names)} modules, {total / 1024:.0f} KiB comment-stripped; "
          f"{bad} would be rejected as they stand; cap is {CAP_BYTES // 1024} KiB per submission.")
    return 1 if bad else 0


def cmd_closure(args):
    order = closure(args.roots)
    total = 0
    for nme in order:
        _, _, size, _ = lint_module(nme)
        total += size
        print(f"{size / 1024:8.1f} KiB  {nme}")
    verdict = "within" if total <= CAP_BYTES else "OVER"
    print(f"\n{len(order)} modules, {total / 1024:.1f} KiB comment-stripped: {verdict} the {CAP_BYTES // 1024} KiB cap "
          f"({100 * total / CAP_BYTES:.0f}%).")
    return 0


def assemble_text(roots, final=None, closing=None):
    order = closure(roots)
    parts = [f"import {STATEMENT_IMPORT}", ""]
    for nme in order:
        parts += ["section", body_for_assembly(nme), "end", ""]
    if final:
        parts.append(f"theorem OMA.solution : type_of% @{TARGET} :=\n  {final}")
    elif closing:
        parts.append(closing)
    return "\n".join(parts) + "\n", order


def run_lint(text):
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        (tmp / "proofs").mkdir()
        (tmp / "statements").mkdir()
        (tmp / "proofs" / f"{PROBLEM}.lean").write_text(text, encoding="utf-8")
        shutil.copy(ROOT / "statements" / f"{PROBLEM}.lean", tmp / "statements")
        out = subprocess.run([sys.executable, "-I", str(ROOT / "tools" / "lint.py"),
                              f"proofs/{PROBLEM}.lean", str(ROOT / "data" / "catalog.json")],
                             cwd=tmp, capture_output=True, text=True)
        try:
            return json.loads(out.stdout)
        except json.JSONDecodeError:
            return {"ok": False, "errors": [out.stdout[-500:] + out.stderr[-500:]]}


def cmd_assemble(args):
    text, order = assemble_text(args.roots, args.final, args.closing)
    size = len(text.encode("utf-8"))
    out = pathlib.Path(args.out)
    out.write_text(text, encoding="utf-8")
    print(f"wrote {out}: {len(order)} modules, {size / 1024:.1f} KiB "
          f"({'within' if size <= CAP_BYTES else 'OVER'} the {CAP_BYTES // 1024} KiB cap)")
    if args.lint:
        res = run_lint(text)
        print("tools/lint.py:", "ok" if res.get("ok") else "REJECTED")
        for e in res.get("errors", []):
            print("   ", e)
        return 0 if res.get("ok") else 1
    return 0


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|nonrec|noncomputable)\s+)*"
                  r"(theorem|lemma)\s+([^\s:({\[⦃]+)")
PREFIX_LINE = re.compile(r"^(?:set_option\b.*\bin|omit\b.*\bin|open\b.*\bin|include\b.*\bin|@\[[^\]]*\])\s*$")


def prune_text(text, needed_raw):
    """Drop top-level theorem/lemma blocks whose full name is not needed."""
    needed = set()
    for n in needed_raw:
        n = n.strip()
        if not n:
            continue
        n = re.sub(r"^_private\..*?\.0\.", "", n)       # private names: keep the user-facing part
        parts = n.split(".")
        for i in range(1, len(parts) + 1):                # auxiliary constants keep their parent
            needed.add(".".join(parts[:i]))
    lines = text.split("\n")
    # chunks start at every line whose first character is not a space
    starts = [i for i, l in enumerate(lines) if l[:1] not in ("", " ", "\t")]
    chunks = [(a, b) for a, b in zip(starts, starts[1:] + [len(lines)])]
    head = lines[:starts[0]] if starts else lines
    stack = []                                            # (kind, name)
    info = []                                             # (a, b, short name or None, needed?)
    for a, b in chunks:
        first = lines[a]
        m_ns = re.match(r"^namespace\s+(\S+)", first)
        m_sec = re.match(r"^section\b\s*(\S*)", first)
        m_end = re.match(r"^end\b\s*(\S*)", first)
        if m_ns:
            stack.append(("ns", m_ns.group(1)))
        elif m_sec:
            stack.append(("sec", m_sec.group(1)))
        elif m_end and stack:
            stack.pop()
        m = DECL.match(first)
        if m:
            name = m.group(2)
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = ".".join([n for k, n in stack if k == "ns"] + [name])
            info.append((a, b, full.split(".")[-1], full in needed))
        else:
            info.append((a, b, None, True))
    # A lemma that simp uses by definitional unfolding (proved by rfl) leaves no trace in the proof
    # term, and neither does a name that only occurs in a hint list.  So also keep every theorem
    # whose short name occurs as a token in the text that is kept, until nothing changes.
    kept_flags = [k for (_, _, _, k) in info]
    changed = True
    while changed:
        changed = False
        kept_text = "\n".join("\n".join(lines[a:b]) for (a, b, _, _), k in zip(info, kept_flags) if k)
        for i, (a, b, short, _) in enumerate(info):
            if kept_flags[i] or short is None:
                continue
            if re.search(r"(?<![\w.'])" + re.escape(short) + r"(?![\w'])", kept_text):
                kept_flags[i] = True
                changed = True
    keep = []
    removed = kept_thm = 0
    removed_bytes = 0
    for (a, b, short, _), k in zip(info, kept_flags):
        if k:
            keep.append((a, b))
            kept_thm += short is not None
        else:
            removed += 1
            removed_bytes += sum(len(l.encode("utf-8")) + 1 for l in lines[a:b])
            while keep and PREFIX_LINE.match(lines[keep[-1][0]]) and keep[-1][1] - keep[-1][0] == 1:
                pa, pb = keep.pop()
                removed_bytes += len(lines[pa].encode("utf-8")) + 1
    out = head[:]
    for a, b in keep:
        out += lines[a:b]
    result = re.sub(r"\n{3,}", "\n\n", "\n".join(out))
    return result, removed, kept_thm, removed_bytes


def cmd_prune(args):
    text = pathlib.Path(args.assembled).read_text(encoding="utf-8")
    needed = pathlib.Path(args.needed).read_text(encoding="utf-8").splitlines()
    result, removed, kept, nbytes = prune_text(text, needed)
    pathlib.Path(args.out).write_text(result, encoding="utf-8")
    before, after = len(text.encode("utf-8")), len(result.encode("utf-8"))
    print(f"removed {removed} theorems, kept {kept}; {before / 1024:.1f} KiB -> {after / 1024:.1f} KiB "
          f"({100 * after / CAP_BYTES:.0f}% of the cap)")
    return 0


def cmd_lint(args):
    res = run_lint(pathlib.Path(args.file).read_text(encoding="utf-8"))
    print("tools/lint.py:", "ok" if res.get("ok") else "REJECTED")
    for e in res.get("errors", []):
        print("   ", e)
    return 0 if res.get("ok") else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("audit"); a.add_argument("modules", nargs="*"); a.add_argument("-v", "--verbose", action="store_true")
    a.set_defaults(fn=cmd_audit)
    c = sub.add_parser("closure"); c.add_argument("roots", nargs="+"); c.set_defaults(fn=cmd_closure)
    s = sub.add_parser("assemble"); s.add_argument("roots", nargs="+"); s.add_argument("--out", required=True)
    s.add_argument("--final"); s.add_argument("--closing"); s.add_argument("--lint", action="store_true")
    s.set_defaults(fn=cmd_assemble)
    pr = sub.add_parser("prune"); pr.add_argument("assembled"); pr.add_argument("needed")
    pr.add_argument("--out", required=True); pr.set_defaults(fn=cmd_prune)
    li = sub.add_parser("lint"); li.add_argument("file"); li.set_defaults(fn=cmd_lint)
    args = ap.parse_args()
    sys.exit(args.fn(args))


if __name__ == "__main__":
    main()
