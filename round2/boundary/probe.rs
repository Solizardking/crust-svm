//! Read-only observation of the same LiteSVM constructor used by the unchanged harness.
//! Link against the existing locked harness dependencies; no accounts, transactions or RPC.

use litesvm::LiteSVM;
use solana_rent::Rent;

fn main() {
    let svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    let rent: Rent = svm.get_sysvar();
    #[allow(deprecated)]
    let threshold = f64::from_le_bytes(rent.exemption_threshold);
    println!(
        "{{\"schema\":\"crust-svm/runtime-rent-probe/v1\",\"lamportsPerByte\":{},\"exemptionThreshold\":{},\"minimum0\":{},\"minimum16\":{}}}",
        rent.lamports_per_byte,
        threshold,
        svm.minimum_balance_for_rent_exemption(0),
        svm.minimum_balance_for_rent_exemption(16),
    );
}
