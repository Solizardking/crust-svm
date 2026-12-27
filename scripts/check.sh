#!/usr/bin/env bash
# Everything CI runs: build, tests, then prove, build, verify, test and replay every example.
set -euo pipefail
cd "$(dirname "$0")/.."

lake -q build CrustSVM crust-svm tests
lake -q test
(cd harness && cargo build --locked)

crust=.lake/build/bin/crust-svm
svm=harness/target/debug/crust-svm-harness
for file in examples/*.crust; do
  name=$(basename "$file" .crust)
  echo "== $name"
  "$crust" check --deny-warnings "$file"
  "$crust" build "$file"
  "$crust" verify "$file" "build/$name.so"
  "$crust" test "$file"
  "$svm" replay "build/$name.so" "build/$name.vectors.json"
done
"$svm" increment build/counter.so fixtures/increment.json
echo "all checks passed"

# Run fuzzing and benchmark scripts
./scripts/fuzz.sh
./scripts/benchmark.sh
