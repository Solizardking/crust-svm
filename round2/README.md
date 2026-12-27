# Round 2: measured boundary tests and paired SBF benchmark

This contribution adds tests and measurements for issue #6. It does not change the
compiler, original harness, production examples or original checks.

Baseline: `227bdf925efd327585ab422a1485e68c552bdb52`.

## Results

- The unchanged `scripts/check.sh` printed `all checks passed` on Windows.
- [Boundary results](boundary/RESULTS.md): 405 arithmetic cases agreed with independent
  arithmetic and the real VM. Ten actual rent-boundary cases produced six successes,
  two expected arithmetic errors and two confirmed rent exclusions. Two additional
  old-threshold controls succeeded.
- Six multi-byte/truncation/extension changes were rejected by the artifact checker,
  CLI verifier and original-ELF vector binding.
- A false changed specification was rejected. A weaker true specification was accepted.
  Three receipt edits were accepted because `verify` rebuilds from source and does not
  consume the receipt. These accepted changes are reported, not hidden as rejections.
- [Benchmark results](benchmark/STATUS.md): all four programs agreed on all 1,700 stored
  inputs: 480 accepted, 1,220 expected rejections, zero exclusions and zero mismatches.
  Successful-case CU and final ELF sizes are measured; neither implementation wins
  every comparison. Rejected-case CU is outside this benchmark's scope.

The first rent fixture used an outdated minimum. A read-only probe of the locked VM
observed 5080 lamports per byte and minima of 650,240 and 731,520. Tests now use those
observed runtime values; the original failed run remains in the boundary evidence.

The original QA passed before a Windows executable-lookup failure in the new benchmark
driver. That driver was fixed. The final benchmark-only run records `--skip-check` and
links to the separate successful original-check log. Only the directory named
`paired-20261226-windows-final` is the authoritative paired measurement.

## Rerun

After installing the pinned tools and building the normal project and harness:

```sh
python round2/boundary/run.py --seed 20261226
python round2/benchmark/run.py --platform-tools /absolute/path/to/platform-tools
```

The benchmark command normally runs `scripts/check.sh` as well. The two detailed
READMEs describe Windows tool paths, the native linker environment, pins, input hashes,
classification rules and evidence. All inputs are synthetic and execution is local.
The Rust reference is not formally proved equivalent on every possible input.
