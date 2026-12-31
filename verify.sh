#!/usr/bin/env bash
# Run from this directory with lake env bash verify.sh
set -euo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
echo 'Compiling the original source'
lean -t 0 -DwarningAsError=true -o ThreeKnots.olean ThreeKnots.lean
echo 'Compiling the audit supplement'
lean -t 0 -DwarningAsError=true -o KnotAudit.olean KnotAudit.lean
echo 'Replaying project declarations and checking all theorem dependencies'
lean -DwarningAsError=true --run Replay.lean
echo 'Lean verification finished successfully.'
