# Round 2 functional boundary checks

These are local compiler and LiteSVM checks. They do not use a wallet, an RPC endpoint, deployed
programs or funds. They do not search for hash collisions or change any production checker.

[Measured Windows results and the preserved initial rent finding](RESULTS.md) are included with
the raw evidence.

From the repository root, after the pinned toolchains and normal build are available:

```sh
lake build
(cd harness && cargo build --locked)
python round2/boundary/run.py --seed 20261226
```

The last command is the deterministic seeded rerun. On Windows, `--lake`, `--crust` and
`--harness` accept absolute executable paths. `--out` selects an evidence directory; the default
is `build/round2-boundary`. All generated files stay there. The driver exits nonzero on an
unexpected observation and always writes `report.json`, including completed commands, actual
exit codes, elapsed wall time and the first unexpected outcome. Raw output is in `logs/`.
For a separate, already built checkout of the same revision, `--lean` and `--lean-path` can run
Lean directly against those compiled libraries without changing that checkout's Lake cache.
The driver compiles `probe.rs` with the host `rustc` against the already built, locked harness
libraries. `--rustc` selects that compiler; `--rent-probe` can select a probe already built against
those same libraries. Windows compilation needs the same native linker environment as the harness.

`Boundary.lean` is read as ordinary local Lean code. It compiles the two checked-in fixtures and
uses the existing `Tester.runCase` to produce expected exit codes and account bytes. An independent
calculation with unbounded natural numbers checks those source outcomes. Python checks the
arithmetic vectors again with its own integer operations before the unchanged Rust harness replays
them against the real ELF. The vectors retain the SHA-256 of that exact ELF.

| Group | Inputs and required observations |
| --- | --- |
| Arithmetic | 405 cases across add, subtract, multiply, divide and modulo: all pairs from 0, 1, 2^32, 2^63 and 2^64−1; nearby values; and 32 additional pairs from a specified wrapping u64 LCG. Successful results and overflow, underflow or zero-divisor errors must match. |
| Rent | 10 transfers at the actual runtime minima: final source/destination balances one lamport below, exactly at and one above the rent minimum; zero balances; source underflow; destination overflow. Two extra controls retain the original 6960-based assumption. Successful source semantics may be excluded by the runtime; exclusions are not accepted cases. |
| Seeded sampling | The existing CLI tester also runs 256 samples per arithmetic instruction with the same seed; its retained vectors are replayed separately. |
| ELF changes | Six changes: two header bytes, two middle bytes, two tail bytes, three separated bytes, two-byte truncation and two-byte extension. The artifact checker and `verify` must each reject all six. Replaying the changed files with the original vectors must also reject the different ELF before execution. |
| Specification changes | The same executable body with a false specification must fail verification. A weaker true specification must verify. Specifications are checked separately from executable byte equality. |
| Receipt changes | Change the recorded source hash, ELF hash, and listed checks/obligations in turn. Verification should still succeed: `verify` rebuilds from the source and does not consume the receipt. A receipt is a build record, not a verification input. |

For rent, the fixture reads the actual sysvar from `LiteSVM::new()` before it generates source
vectors. It also reads the runtime's own minimum-balance API. This matters: the first real run
failed because the assumed `(128 + data_bytes) * 6960` threshold did not match this LiteSVM
configuration. The two cases labeled below that old threshold were accepted. The original failed
run and exact source files are preserved in `build/round2-boundary/initial-rent-assumption.zip`.

An independent probe then observed 5080 lamports per byte, an exemption threshold of 1, and actual
minima of **731,520** for the 16-byte state and **650,240** for the empty destination. LiteSVM
0.18.2 enables its bundled mainnet feature set; that list includes the 5080 rate feature. This is
a configuration difference, not a compiler arithmetic or hash failure. `probe.rs` reads the same
constructor used by the unchanged harness; it makes no network requests. The suite requires
actual observations on both sides of the observed thresholds and keeps the two old-threshold
cases as explicit controls. It does not relabel them as runtime exclusions.

The harness normally hides the reason for an excluded success. For each deliberately below-rent
case, the driver preserves the original vector and creates an extra `diagnostic-*.json` with a
deliberately wrong expected error code. This negative control must exit **1**, print a mismatch,
and name `InsufficientFundsForRent`. Its mismatch is expected diagnostic evidence; it is never
included in the real semantic agreement totals.

The report distinguishes genuine accepted transactions, program rejections with the expected
error, runtime exclusions, and unexpected outcomes. The harness's compute-unit observations and
the driver's wall times describe only this local run. None is a proof for every input or evidence
about a deployed program. `scripts/check.sh` remains the separate full baseline check and is not
modified or replaced by this suite.
