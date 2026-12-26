#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:---real}" in
  --real|--core) ;;
  *) echo 'Usage: bash check.sh [--core|--real]' >&2; exit 2 ;;
esac
out="$(mktemp -d "$PWD/.odd-build.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in CliffordOdd_Blocks-v7 OddBlockGeneration OddWordBridge OddScalarExtension OddBranchMaps OddTargetCharacterization OddTheorem1_Final; do
  echo "Checking $module"
  lean -o "$out/$module.olean" "$module.lean"
done
echo 'Kernel replay of the coordinate proof'
LEAN_PATH="$out" leanchecker --fresh -v OddTheorem1_Final
if [[ "${1:---real}" == "--real" ]]; then
  mkdir -p "$out/Real"
  echo 'Checking Real.OddTheorem1_Real'
  lean -o "$out/Real/OddTheorem1_Real.olean" Real/OddTheorem1_Real.lean
  echo 'Kernel replay of the real module against its imports'
  leanchecker -v Real.OddTheorem1_Real
  echo 'Auditing the final declarations'
  printf '%s\n' 'import Real.OddTheorem1_Real' '#check OddCl.theorem1_odd_real' '#print axioms OddCl.splitEquiv' '#print axioms OddCl.suEquiv' '#print axioms OddCl.theorem1_odd_real' | lean --stdin | tee "$out/audit.txt"
  for decl in OddCl.splitEquiv OddCl.suEquiv OddCl.theorem1_odd_real; do
    grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt" || { echo "Unexpected axioms for $decl" >&2; exit 1; }
  done
fi
echo 'All requested checks passed.'
