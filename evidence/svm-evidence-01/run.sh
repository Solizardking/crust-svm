#!/usr/bin/env bash
# Local evidence run for one Crust-SVM revision. Needs elan, rustup and python3.
# No wallet, RPC, deployment or signing.
# usage: run.sh <clean crust-svm checkout> <new output directory>
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
mkdir -p "$out/logs" "$out/build" "$out/work"
cp "$here/turnstile.crust" "$out/work/"
file="$out/work/turnstile.crust"
: > "$out/results.tsv"

clean() { sed -e "s|$out|<out>|g" -e "s|$src|<src>|g" -e "s|$here|<evidence>|g" -e "s|$HOME|<home>|g"; }

# step <name> <command...>: log the command and its output, record passed/failed.
step() {
  local name=$1 code
  shift
  { printf '$ %s\n' "$*"; "$@" 2>&1; code=$?; printf '[exit %s]\n' "$code"; echo "$code" > "$out/code"; } | clean > "$out/logs/$name.log"
  code=$(cat "$out/code"); rm "$out/code"
  if [ "$code" = 0 ]; then printf '%s\tpassed\n' "$name"; else printf '%s\tfailed\n' "$name"; fi >> "$out/results.tsv"
  tail -n 15 "$out/logs/$name.log"
}

cd "$src"
{
  echo "revision $(git rev-parse HEAD)"
  echo "tracked changes before build: $(git status --porcelain | wc -l | tr -d ' ')"
  echo "host $(uname -s) $(uname -m)"
  lake --version
  lean --version
  (cd harness && rustc --version && cargo --version)
  python3 --version
} | clean > "$out/logs/toolchain.log"

step lake-build lake -q build CrustSVM crust-svm tests
step lake-test lake -q test
# run from harness/ so that rustup honours harness/rust-toolchain.toml
step harness-build sh -c 'cd harness && rustc --version && cargo build --locked'

crust="$src/.lake/build/bin/crust-svm"
svm="$src/harness/target/debug/crust-svm-harness"
step check "$crust" check --deny-warnings "$file"
step core sh -c '"$1" core "$2" > "$3"' core "$crust" "$file" "$out/build/core.txt"
step build "$crust" build "$file" -o "$out/build"
step verify "$crust" verify "$file" "$out/build/turnstile.so"
step test "$crust" test "$file" -o "$out/build"
step replay "$svm" replay "$out/build/turnstile.so" "$out/build/turnstile.vectors.json"

cat > "$out/work/axioms.lean" <<'LEAN'
import CrustSVM
crust_file "turnstile.crust"
crust_verify turnstile
#check @turnstile.verified
#print axioms turnstile.verified
#check @CrustSVM.verified_on_chain
#print axioms CrustSVM.verified_on_chain
#print axioms CrustSVM.check_sound
LEAN
step axioms lake env lean "$out/work/axioms.lean"

if [ -f scripts/receipt_inventory.py ]; then
  step unit-tests python3 -m unittest discover -s scripts/tests -p test_receipt_inventory.py -v
  step inventory python3 scripts/receipt_inventory.py "$out/build/turnstile.receipt.json" "$file" "$out/build/core.txt" "$out/build/turnstile.so"
  step mutations python3 "$here/mutate.py" "$src/scripts/receipt_inventory.py" "$out/build/turnstile.receipt.json" "$file" "$out/build/core.txt" "$out/build/turnstile.so" "$out/work/mutations"
fi

(cd "$out" && sha256sum work/turnstile.crust build/core.txt build/turnstile.so build/turnstile.receipt.json build/turnstile.json build/turnstile.vectors.json) > "$out/SHA256SUMS"
echo "tracked changes after run: $(git status --porcelain --untracked-files=no | wc -l | tr -d ' ')" >> "$out/logs/toolchain.log"
rm -rf "$out/work/mutations"
cat "$out/results.tsv" "$out/SHA256SUMS" "$out/logs/toolchain.log"
! grep -q failed "$out/results.tsv"
