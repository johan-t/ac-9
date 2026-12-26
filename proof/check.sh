#!/bin/sh
# Compiles the proof and fails if a theorem uses `sorry` or an unexpected axiom.
set -e
cd "$(dirname "$0")"
lean -o AC9.olean AC9.lean
LEAN_PATH=. lean Axioms.lean | tee axioms.txt
test "$(grep -c "AC9\." axioms.txt)" -eq 9
if grep "depends on axioms" axioms.txt | sed 's/.*\[//; s/\].*//; s/, /\n/g' | grep -vxE "propext|Classical.choice|Quot.sound"; then
  echo "unexpected axiom"; exit 1
fi
echo "ok"
