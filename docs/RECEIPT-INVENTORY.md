# Local artifact identity inventory

Crust-SVM receipts list build checks and obligations. They are not proofs. This optional, read-only helper compares the bytes and digests of three explicitly chosen local files with a receipt, and displays the recorded build checks without running the compiler, proof scripts, or ELF.

From a trusted local Crust-SVM checkout, first review the program/spec and produce its build and elaborated Core text using the normal CLI. Then:

```
python3 scripts/receipt_inventory.py build/counter.receipt.json examples/counter.crust core.txt build/counter.so
```

The `core.txt` file must contain the exact output of `crust-svm core examples/counter.crust`. The program reports a matched identity only if all three digests and the ELF length match and all six expected build checks are recorded true. Proof validity remains `not_checked`, and runtime replay remains `not_run` even when identity matches. Matching a self-supplied receipt does not authenticate its author, establish compiler provenance, establish that a checker ran, or certify deployment.

For independent verification, the separately documented `crust-svm verify` and kernel review of reviewed proof inputs are still required. Use synthetic fixtures only in this helper's tests:

```
python3 -m unittest discover -s scripts/tests -p test_receipt_inventory.py -v
```

No network, execution of the artifact, automatic approval, or signing is performed.
