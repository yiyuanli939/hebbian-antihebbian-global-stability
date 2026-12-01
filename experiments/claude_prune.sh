#!/usr/bin/env bash
# Assemble the import closure of the given modules into one file, keep only the theorems the
# closing theorem needs, recompile the result and run the platform lint on it.
#
#   bash experiments/claude_prune.sh OUT.lean FINAL_THEOREM MODULE...
#
# FINAL_THEOREM is the fully qualified theorem that proves the official target. The script
# appends `theorem OMA.solution : type_of% @<target> := FINAL_THEOREM` and prunes relative to
# OMA.solution.
#
# Dry run before the target is proved: set DRY_CLOSING to Lean text that declares a theorem
# named ClaudeRoot.reduced; it is appended instead and pruning is relative to it. The lint then
# reports the missing OMA.solution, which is expected.
set -euo pipefail
out=$1; final=$2; shift 2
src=$(cd "$(dirname "$0")" && pwd)
fc="$src/../open-math-agents/.oma/formal-conjectures"
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -n "${DRY_CLOSING:-}" ]; then
  python3 "$src/claude_assemble.py" assemble "$@" --out "$work/AsmFull.lean" --closing "$DRY_CLOSING"
  root=ClaudeRoot.reduced
else
  python3 "$src/claude_assemble.py" assemble "$@" --out "$work/AsmFull.lean" --final "$final"
  root=OMA.solution
fi
cd "$fc"
libs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libs"
lean -DautoImplicit=false --root="$work" -o "$work/AsmFull.olean" "$work/AsmFull.lean"
cp "$src/claude_deps.lean4" "$work/Deps.lean"
lean --run "$work/Deps.lean" AsmFull "$root" > "$work/needed.txt"
echo "$(wc -l < "$work/needed.txt" | tr -d ' ') constants of the assembled file are needed by $root"
python3 "$src/claude_assemble.py" prune "$work/AsmFull.lean" "$work/needed.txt" --out "$out"
cp "$out" "$work/Check.lean"
printf '\n#print axioms %s\n' "$root" >> "$work/Check.lean"
lean -DautoImplicit=false "$work/Check.lean"
python3 "$src/claude_assemble.py" lint "$out" || true
