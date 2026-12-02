#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
repo=${1:-"$(dirname -- "$src")"}
fc=$(cd -- "$repo/.oma/formal-conjectures" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/lts-math-check-XXXXXXXX")
mkdir -p "$out"/{FormalConjectures/{OEIS,Wikipedia},OMAStatements,OMAReductions}
cp "$fc"/FormalConjectures/OEIS/{109845,214497}.lean "$out/FormalConjectures/OEIS/"
cp "$fc/FormalConjectures/Wikipedia/Dickson.lean" "$out/FormalConjectures/Wikipedia/"
cp "$repo/statements/oeis-a354499.lean" "$out/OMAStatements/S_oeis_a354499.lean"
cp "$repo/reductions/oeis-a354499.R1.lean" "$out/OMAReductions/R_oeis_a354499_R1.lean"
cp "$src"/A*/*.lean "$out/"
cd "$fc"
lake env bash -eu -o pipefail -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in FormalConjectures/OEIS/109845 FormalConjectures/OEIS/214497 FormalConjectures/Wikipedia/Dickson OMAStatements/S_oeis_a354499 OMAReductions/R_oeis_a354499_R1 A109845Orbit FieldCount PrimeIndex A214497Midpoints A230546WitnessGaps PrimeRuns Audit; do
    lean -R . -o "$m.olean" "$m.lean"
  done
' bash "$out"
