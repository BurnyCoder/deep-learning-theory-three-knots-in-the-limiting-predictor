#!/usr/bin/env bash
# Run with "lake env bash verify-all.sh" from the directory of the proof.
# Optionally pass /absolute/path/to/lean4lean as the first argument.
set -euo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p results
lean --version | tee results/compile.log
for m in ThreeKnots KnotAudit LimitCheck; do
  echo "Compiling $m" | tee -a results/compile.log
  lean -t 0 -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee -a results/compile.log
done
lean -t 0 -DwarningAsError=true --run ReplayAll.lean 2>&1 | tee results/replay.log
if [[ $# -ge 1 ]]; then
  for m in ThreeKnots KnotAudit LimitCheck; do
    echo "Checking $m with Lean4Lean"
    "$1" --verbose "$m" > "results/$m.lean4lean.log" 2>&1 || {
      tail -30 "results/$m.lean4lean.log"; exit 1;
    }
    count=$(grep -c '^adding thmDecl ' "results/$m.lean4lean.log")
    grep -q "including $count theorem constants" <(grep "^$m kernel" results/replay.log)
    echo "$m passed with $count theorem constants" | tee -a results/compile.log
  done
fi
python3 sectors.py | tee results/sectors.log
echo "Verification completed successfully." | tee -a results/compile.log
