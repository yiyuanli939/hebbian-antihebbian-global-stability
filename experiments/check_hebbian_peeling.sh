#!/usr/bin/env bash
# Check the spectral-sector and boundary modules using the project's pinned Lean.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc="$src/../open-math-agents/.oma/formal-conjectures"
cd "$fc"
export PATH="$HOME/.elan/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
project_libs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$project_libs"
lean --version
modules=(
  HebbianSpectralPeeling HebbianStationaryRank HebbianFloorContact HebbianSectorResponse
  CodexHebbianOmegaChains CodexHebbianChainLyapunov CodexHebbianOmegaPeeling
  CodexCollapseFastTime HebbianTrappedFibers HebbianVolumeGrowth
  HebbianEigenvolume HebbianCompetingVolumes
  HebbianFirstSector HebbianEndpointTraceWitness HebbianBoxExtrema
  HebbianRaiseSector HebbianShiftedSolution HebbianCompleteHistory
  HebbianCone HebbianCompleteHistoryODE
)
# Use an ordered list directly, or resolve all local imports of named targets.
if [ "${1:-}" = "--interior" ]; then
  set -- --deps HebbianInteriorConclusion HebbianPolynomialVolume HebbianOrbitEnd
fi
if [ "${1:-}" = "--deps" ]; then
  shift
  python3 - "$src" "$@" >"$work/modules" <<'PYMODULES'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
targets = sys.argv[2:]
if not targets:
    raise SystemExit("--deps needs at least one target")
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    source = root / (name + '.lean')
    for dependency in re.findall(r'^import (\w+)$', source.read_text(), re.M):
        if (root / (dependency + '.lean')).is_file():
            visit(dependency)
    print(name)
for target in targets:
    if not re.fullmatch(r'\w+', target) or not (root / (target + '.lean')).is_file():
        raise SystemExit(f"Unknown local module: {target}")
    visit(target)
PYMODULES
  modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done <"$work/modules"
elif [ "$#" -gt 0 ]; then
  modules=("$@")
fi
for module in "${modules[@]}"; do
  source_file="$src/$module.lean"
  before=$(shasum -a 256 "$source_file")
  lean -j 2 -DautoImplicit=false -DwarningAsError=true --root="$src" \
    -o "$work/$module.olean" "$source_file"
  after=$(shasum -a 256 "$source_file")
  if [ "$before" != "$after" ]; then
    echo "Source changed during compilation: $source_file" >&2
    exit 1
  fi
  echo "$after" | tee -a "$work/source-hashes"
done
python3 - "$src" "$work" "${modules[@]}" <<'PY'
import pathlib, re, sys
src, work = map(pathlib.Path, sys.argv[1:3])
imports, declarations = [], []
for module in sys.argv[3:]:
    imports.append('import ' + module)
    contents = (src / (module + '.lean')).read_text()
    namespace = re.search(r'^namespace ([\w.]+)$', contents, re.M)[1]
    for name in re.findall(r'^theorem (\w+)\b', contents, re.M):
        declarations.append(f'{namespace}.{name}')
(work / 'Audit.lean').write_text('\n'.join(imports + ['#print axioms ' + n for n in declarations]))
(work / 'names').write_text('\n'.join(declarations))
PY
lean -j 2 -DautoImplicit=false "$work/Audit.lean" >"$work/axioms"
python3 - "$work" <<'PY'
import pathlib, re, sys
work = pathlib.Path(sys.argv[1])
names = set((work / 'names').read_text().splitlines())
output = (work / 'axioms').read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
clean = set(re.findall(r"'([^']+)' does not depend on any axioms", output))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, raw in reports:
    extra = {x.strip() for x in raw.split(',')} - allowed
    if extra:
        raise SystemExit(f'{name}: unexpected axioms {extra}')
    clean.add(name)
if clean != names:
    raise SystemExit(f'Audit coverage mismatch: {clean ^ names}')
print(f'{len(clean)} public theorem axiom lists checked.')
PY
shasum -a 256 -c "$work/source-hashes" >/dev/null
