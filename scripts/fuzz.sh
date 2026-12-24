#!/usr/bin/env bash
# Part A single-command rerun: adversarial u64, rent-exempt, multi-byte ELF, spec & receipt suite.
set -euo pipefail
cd "$(dirname "$0")/.."

lake -q build CrustSVM crust-svm tests
lake -q test
(cd harness && cargo build --locked)

crust=.lake/build/bin/crust-svm
svm=harness/target/debug/crust-svm-harness
for file in examples/*.crust; do
  name=$(basename "$file" .crust)
  "$crust" build "$file" -o build
  "$crust" verify "$file" "build/$name.so" --receipt "build/$name.receipt.json"
  "$crust" test "$file" --cases 3000 --seed 20261224 -o build
  "$svm" replay "build/$name.so" "build/$name.vectors.json"
done
echo "adversarial fuzz and mutation suite passed"
