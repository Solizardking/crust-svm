//! Paired execution on the identical vector cases, with independent ELF hash bindings.
//! Dependencies/versions match the baseline harness. This does not change that harness.
use {
    litesvm::LiteSVM,
    serde_json::{json, Value},
    sha2::{Digest, Sha256},
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::{Transaction, TransactionError},
    std::{collections::BTreeMap, fs, process::exit},
};
fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}
fn hex(b: &[u8]) -> String { b.iter().map(|v| format!("{v:02x}")).collect() }
fn sha(b: &[u8]) -> String { hex(&Sha256::digest(b)) }
fn text<'a>(v: &'a Value, k: &str) -> &'a str { v[k].as_str().unwrap_or_else(|| panic!("missing `{k}`")) }
fn num(v: &Value, k: &str) -> u64 { text(v, k).parse().expect("u64") }
fn addr(s: &str) -> Address { Address::new_from_array(unhex(s).try_into().expect("32-byte address")) }

#[derive(Debug, PartialEq)]
enum Seen {
    Success { cu: u64, post: Vec<(u64, Vec<u8>)> },
    Program(InstructionError),
    Runtime(TransactionError),
}
impl Seen {
    fn label(&self) -> String {
        match self {
            Self::Success { .. } => "accepted".into(),
            Self::Program(e) => format!("program:{e:?}"),
            Self::Runtime(e) => format!("runtime:{e:?}"),
        }
    }
    fn cu(&self) -> Option<u64> { if let Self::Success { cu, .. } = self { Some(*cu) } else { None } }
    fn valid(&self, case: &Value) -> bool {
        let want = num(case, "code");
        match self {
            Self::Success { post, .. } if want == 0 => {
                let expected = case["post"].as_array().expect("post");
                expected.len() == post.len() && expected.iter().zip(post).all(|(e, got)| {
                    let lamports = num(e, "lamports");
                    lamports == got.0 && if lamports == 0 { got.1.is_empty() } else { unhex(text(e, "data")) == got.1 }
                })
            }
            Self::Program(e) if want != 0 => *e == InstructionError::from(want),
            // A below-rent case is excluded, never accepted. Other runtime failures fail.
            Self::Runtime(TransactionError::InsufficientFundsForRent { .. }) if want == 0 => true,
            _ => false,
        }
    }
}
fn run(elf: &[u8], program: Address, case: &Value) -> Seen {
    // Fresh runtime per case and compiler. No warmup, batching, previous state, or CPU timing.
    let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    svm.add_program(program, elf).expect("ELF loader");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).expect("synthetic fee payer");
    let accounts = case["accounts"].as_array().expect("accounts");
    let mut metas = Vec::new();
    for a in accounts {
        let key = addr(text(a, "key"));
        svm.set_account(key, Account {
            lamports: num(a, "lamports"), data: unhex(text(a, "data")), owner: addr(text(a, "owner")),
            executable: false, rent_epoch: u64::MAX,
        }).expect("set synthetic account");
        metas.push(AccountMeta { pubkey: key, is_signer: a["signer"].as_bool().expect("signer"), is_writable: a["writable"].as_bool().expect("writable") });
    }
    let ix = Instruction { program_id: program, accounts: metas, data: unhex(text(case, "data")) };
    let tx = Transaction::new_unsigned(Message::new(&[ix], Some(&payer.pubkey())));
    match svm.send_transaction(tx) {
        Ok(meta) => Seen::Success {
            cu: meta.compute_units_consumed,
            post: accounts.iter().map(|a| svm.get_account(&addr(text(a, "key"))).map_or((0, vec![]), |a| (a.lamports, a.data))).collect(),
        },
        Err(f) => match f.err {
            TransactionError::InstructionError(0, e) => Seen::Program(e),
            e => Seen::Runtime(e),
        },
    }
}
#[derive(Default)]
struct Tally {
    accepted: usize, rejected: usize, excluded: usize, mismatched: usize,
    baseline_cu: Vec<u64>, reference_cu: Vec<u64>,
}
fn stats(values: &mut [u64]) -> Value {
    values.sort_unstable();
    if values.is_empty() { Value::Null } else { json!({
        "count": values.len(), "min": values[0], "max": values[values.len()-1],
        "medianUpper": values[values.len()/2], "sum": values.iter().sum::<u64>(),
    }) }
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 5 {
        eprintln!("usage: crust-equivalence-benchmark <baseline.so> <source.vectors.json> <reference.so> <reference.bound.json> <result.json>");
        exit(2);
    }
    let baseline_elf = fs::read(&args[0]).expect("baseline ELF");
    let source_raw = fs::read(&args[1]).expect("source vectors");
    let source: Value = serde_json::from_slice(&source_raw).expect("source JSON");
    let reference_elf = fs::read(&args[2]).expect("reference ELF");
    let reference_raw = fs::read(&args[3]).expect("reference vectors");
    let bound: Value = serde_json::from_slice(&reference_raw).expect("reference JSON");
    assert_eq!(text(&source, "schema"), "crust-svm/vectors/v1");
    assert_eq!(text(&bound, "schema"), "crust-svm/vectors/v1");
    assert_eq!(text(&source, "elfSha256"), sha(&baseline_elf), "source ELF hash binding");
    assert_eq!(text(&bound, "elfSha256"), sha(&reference_elf), "reference ELF hash binding");
    assert_eq!(text(&bound["binding"], "sourceVectorSha256"), sha(&source_raw), "source vector provenance");
    assert_eq!(text(&bound["binding"], "sourceElfSha256"), sha(&baseline_elf), "source ELF provenance");
    for field in ["program", "programId", "cases"] { assert_eq!(source[field], bound[field], "semantic field `{field}` changed"); }
    let program = addr(text(&source, "programId"));
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    let mut rows = Vec::new();
    let mut good = true;
    for (index, case) in source["cases"].as_array().expect("cases").iter().enumerate() {
        let b = run(&baseline_elf, program, case);
        let r = run(&reference_elf, program, case);
        let mut agrees = b.valid(case) && r.valid(case) && b.label() == r.label();
        if let (Seen::Success { post: bp, .. }, Seen::Success { post: rp, .. }) = (&b, &r) { agrees &= bp == rp; }
        let t = tallies.entry(text(case, "instruction").into()).or_default();
        if !agrees {
            good = false; t.mismatched += 1;
            eprintln!("MISMATCH {index} {} defect `{}`: baseline={}, reference={}, expected={}", text(case, "instruction"), text(case, "defect"), b.label(), r.label(), num(case, "code"));
        } else {
            match (&b, &r) {
                (Seen::Success { cu: bc, .. }, Seen::Success { cu: rc, .. }) => { t.accepted += 1; t.baseline_cu.push(*bc); t.reference_cu.push(*rc); }
                (Seen::Program(_), _) => t.rejected += 1,
                _ => t.excluded += 1,
            }
        }
        rows.push(json!({"index": index, "instruction": case["instruction"], "defect": case["defect"], "expectedCode": case["code"], "agrees": agrees,
            "baseline": {"classification": b.label(), "cu": b.cu()}, "reference": {"classification": r.label(), "cu": r.cu()}}));
    }
    let mut summaries = BTreeMap::new();
    for (name, mut t) in tallies {
        let summary = json!({"accepted": t.accepted, "rejected": t.rejected, "excludedRent": t.excluded, "mismatched": t.mismatched,
            "baselineCu": stats(&mut t.baseline_cu), "referenceCu": stats(&mut t.reference_cu)});
        println!("{} {name}: {summary}", text(&source, "program"));
        summaries.insert(name, summary);
    }
    let report = json!({"schema": "crust-svm/paired-benchmark/v1", "program": source["program"], "allAgree": good,
        "baseline": {"elfSha256": sha(&baseline_elf), "elfBytes": baseline_elf.len()},
        "reference": {"elfSha256": sha(&reference_elf), "elfBytes": reference_elf.len()},
        "sourceVectorSha256": sha(&source_raw), "referenceVectorSha256": sha(&reference_raw),
        "method": "Fresh LiteSVM 0.18.2 for each case and compiler, default compute budget, sigverify=false, blockhash_check=false; successful paired cases only in CU summaries; upper median; below-rent cases excluded, never accepted",
        "instructions": summaries, "cases": rows});
    fs::write(&args[4], serde_json::to_vec_pretty(&report).expect("report JSON")).expect("write report");
    exit(if good { 0 } else { 1 });
}
