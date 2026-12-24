#!/usr/bin/env bash
# Part B single-command rerun: CU and binary-size benchmark (crust-svm vs Solizardking/Crust).
set -euo pipefail
cd "$(dirname "$0")/.."

lake -q build CrustSVM crust-svm
(cd harness && cargo build --locked)
python3 benchmarks/run_bench.py
echo "benchmark results written to benchmarks/results.json"
