#!/usr/bin/env bash
# Reproduce every machine check behind the Claude files of 2026-12-01.
#   bash experiments/check_claude.sh            Lean modules, reduction draft lint, assembly audit
#   bash experiments/check_claude.sh --numeric  also the 22 numerical checks (needs numpy and scipy)
#   bash experiments/check_claude.sh --official  only the submitted proof file: hash, lint, strict compile
#                                                with a root-qualified statement guard, axioms
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root="$src/../open-math-agents"
fc="$root/.oma/formal-conjectures"
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$fc"
libs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libs"
lean --version
if [ "${1:-}" = "--official" ]; then
  id=aist-hebbian-antihebbian-global-stability
  proof="$root/proofs/$id.lean"
  shasum -a 256 "$proof"
  cmp -s "$root/statements/$id.lean" "$fc/OMAStatements/S_aist_hebbian_antihebbian_global_stability.lean" \
    && echo "statement module identical to the upstream statement" || { echo "statement module differs"; exit 1; }
  python3 "$src/claude_assemble.py" lint "$proof"
  cp "$proof" "$work/Guarded.lean"
  printf '\nexample : type_of%% @_root_.OMA.S_aist_hebbian_antihebbian_global_stability.main := _root_.OMA.solution\n#print axioms OMA.solution\n' >> "$work/Guarded.lean"
  lean -DautoImplicit=false -DwarningAsError=true "$work/Guarded.lean"
  exit 0
fi
for module in ClaudeHebbianEndgame ClaudeHebbianBridges ClaudeFormEigenbasis; do
  lean -DautoImplicit=false -DwarningAsError=true --root="$src" \
    -o "$work/$module.olean" "$src/$module.lean" > "$work/$module.log"
  if grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/$module.log" | grep -q .; then
    cat "$work/$module.log"; echo "unexpected output from $module"; exit 1
  fi
  echo "$module: $(grep -c 'depends on axioms' "$work/$module.log") theorems, standard axioms only"
done
# The reduction draft, with the statement guard that tools/check.sh appends.
ns=OMA.R_aist_hebbian_antihebbian_global_stability_R1
tgt=OMA.S_aist_hebbian_antihebbian_global_stability.main
cp "$src/ClaudeReductionDraft.lean" "$work/Draft.lean"
printf '\nexample : _root_.%s.H1 → _root_.%s.H2 → _root_.%s.H3 → type_of%% @_root_.%s := _root_.%s.main\n' \
  "$ns" "$ns" "$ns" "$tgt" "$ns" >> "$work/Draft.lean"
lean -DautoImplicit=false -DwarningAsError=true "$work/Draft.lean"
echo "ClaudeReductionDraft: compiles with the statement guard"
mkdir -p "$work/layout/reductions" "$work/layout/statements"
cp "$src/ClaudeReductionDraft.lean" "$work/layout/reductions/aist-hebbian-antihebbian-global-stability.R1.lean"
cp "$root/statements/aist-hebbian-antihebbian-global-stability.lean" "$work/layout/statements/"
(cd "$work/layout" && python3 -I "$root/tools/lint.py" \
  reductions/aist-hebbian-antihebbian-global-stability.R1.lean "$root/data/catalog.json") |
  python3 -c 'import json,sys; d=json.load(sys.stdin); print("ClaudeReductionDraft lint:", "ok" if d["ok"] else d["errors"]); sys.exit(0 if d["ok"] else 1)'
python3 "$src/claude_assemble.py" audit || true
if [ "${1:-}" = "--numeric" ]; then
  /usr/bin/python3 "$src/claude_audit_checks.py" | grep -E "^\[|checks passed"
fi
