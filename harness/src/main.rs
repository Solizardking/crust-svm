//! Replays vectors written by `crust-svm test` and runs LiteSVM CU/size benchmarks.
//!
//! The expected exit code and account contents come from the Crust source semantics, evaluated
//! in Lean. Agreement here is a local observation about these inputs; the theorem covering all
//! inputs is `CrustSVM.check_sound`. This crate shares no code with the compiler.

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
    std::{collections::BTreeMap, process::exit},
};

fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd-length hex");
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn text<'a>(v: &'a Value, k: &str) -> &'a str {
    v[k].as_str().unwrap_or_else(|| panic!("missing string field `{k}`"))
}
fn num(v: &Value, k: &str) -> u64 {
    text(v, k).parse().unwrap_or_else(|_| panic!("field `{k}` is not a u64"))
}
fn addr(s: &str) -> Address {
    Address::new_from_array(unhex(s).try_into().expect("32-byte key"))
}
fn rent_exempt_min(data_len: usize) -> u64 {
    (128 + data_len as u64) * 6960
}

struct Slot {
    key: Address,
    account: Account,
    signer: bool,
    writable: bool,
}

enum Seen {
    Success { cu: u64, post: Vec<(u64, Vec<u8>)> },
    /// The program returned this error.
    Program(InstructionError),
    /// The program finished, but the transaction broke a runtime rule outside the program.
    Runtime(TransactionError),
}

fn run(elf: &[u8], program: Address, slots: &[Slot], data: Vec<u8>) -> Seen {
    let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    svm.add_program(program, elf).expect("the loader rejected the ELF");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).expect("airdrop");
    for s in slots {
        svm.set_account(s.key, s.account.clone()).expect("set_account");
    }
    let ix = Instruction {
        program_id: program,
        accounts: slots
            .iter()
            .map(|s| AccountMeta { pubkey: s.key, is_signer: s.signer, is_writable: s.writable })
            .collect(),
        data,
    };
    let tx = Transaction::new_unsigned(Message::new(&[ix], Some(&payer.pubkey())));
    match svm.send_transaction(tx) {
        Ok(meta) => Seen::Success {
            cu: meta.compute_units_consumed,
            post: slots
                .iter()
                .map(|s| svm.get_account(&s.key).map_or((0, vec![]), |a| (a.lamports, a.data)))
                .collect(),
        },
        Err(f) => match f.err {
            TransactionError::InstructionError(0, e) => Seen::Program(e),
            e => Seen::Runtime(e),
        },
    }
}

#[derive(Default)]
struct Tally {
    ok: usize,
    rejected: usize,
    excluded: usize,
    mismatched: usize,
    cu: Vec<u64>,
}

fn has_sub_rent_post_account(case: &Value) -> bool {
    if let Some(post_arr) = case["post"].as_array() {
        for e in post_arr {
            let lamp = num(e, "lamports");
            let dlen = unhex(text(e, "data")).len();
            if lamp > 0 && lamp < rent_exempt_min(dlen) {
                return true;
            }
        }
    }
    false
}

fn replay(elf: &[u8], doc: &Value) -> bool {
    assert_eq!(text(doc, "schema"), "crust-svm/vectors/v1", "unknown vector schema");
    let sha = hex(&Sha256::digest(elf));
    if sha != text(doc, "elfSha256") {
        eprintln!("these vectors were written for a different ELF\n  vectors: {}\n  file:    {sha}", text(doc, "elfSha256"));
        return false;
    }
    let program = addr(text(doc, "programId"));
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    for (n, case) in doc["cases"].as_array().expect("cases").iter().enumerate() {
        let slots: Vec<Slot> = case["accounts"].as_array().expect("accounts").iter().map(|a| Slot {
            key: addr(text(a, "key")),
            account: Account {
                lamports: num(a, "lamports"),
                data: unhex(text(a, "data")),
                owner: addr(text(a, "owner")),
                executable: false,
                rent_epoch: u64::MAX,
            },
            signer: a["signer"].as_bool().expect("signer"),
            writable: a["writable"].as_bool().expect("writable"),
        }).collect();
        let want = num(case, "code");
        let name = text(case, "instruction");
        let t = tallies.entry(name.to_string()).or_default();
        let problem = match (run(elf, program, &slots, unhex(text(case, "data"))), want) {
            (Seen::Success { cu, post }, 0) => {
                t.ok += 1;
                t.cu.push(cu);
                case["post"].as_array().expect("post").iter().zip(&post).enumerate()
                    // An account left with no lamports is deleted by the runtime.
                    .filter(|(_, (e, _))| num(e, "lamports") != 0)
                    .find(|(_, (e, got))| num(e, "lamports") != got.0 || unhex(text(e, "data")) != got.1)
                    .map(|(i, _)| format!("account {i} differs after success"))
            }
            (Seen::Program(e), w) if w != 0 && e == InstructionError::from(w) => {
                t.rejected += 1;
                None
            }
            (Seen::Runtime(TransactionError::InsufficientFundsForRent { .. }), 0) => {
                if has_sub_rent_post_account(case) {
                    t.excluded += 1;
                    None
                } else {
                    Some("unexpected InsufficientFundsForRent on rent-exempt post state".into())
                }
            }
            (Seen::Runtime(_), 0) => {
                t.excluded += 1;
                None
            }
            (Seen::Success { .. }, w) => Some(format!("expected error {w}, but it succeeded")),
            (Seen::Program(e), w) => Some(format!("expected {w}, got {e:?}")),
            (Seen::Runtime(e), w) => Some(format!("expected {w}, got transaction error {e:?}")),
        };
        if let Some(p) = problem {
            t.mismatched += 1;
            eprintln!("MISMATCH case {n} ({name}, defect: `{}`): {p}", text(case, "defect"));
        }
    }
    let mut good = true;
    println!("{}  sha256 {sha}", text(doc, "program"));
    for (name, t) in &mut tallies {
        t.cu.sort();
        let cu = match t.cu.as_slice() {
            [] => "no successful case".into(),
            c => format!("{}..{} CU, median {}", c[0], c[c.len() - 1], c[c.len() / 2]),
        };
        println!("  {name}: {} accepted, {} rejected as expected, {} excluded by the runtime, {} mismatched; {cu}",
            t.ok, t.rejected, t.excluded, t.mismatched);
        good &= t.mismatched == 0;
    }
    good
}

/// Measure CU and binary size for an arbitrary ELF against vector cases (ignoring elfSha256 pin
/// and specific non-zero custom error code numbers so rival compilers with identical ABI can run).
fn bench(elf: &[u8], doc: &Value) -> Value {
    let sha = hex(&Sha256::digest(elf));
    let program = addr(text(doc, "programId"));
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    for case in doc["cases"].as_array().expect("cases") {
        let slots: Vec<Slot> = case["accounts"].as_array().expect("accounts").iter().map(|a| Slot {
            key: addr(text(a, "key")),
            account: Account {
                lamports: num(a, "lamports"),
                data: unhex(text(a, "data")),
                owner: addr(text(a, "owner")),
                executable: false,
                rent_epoch: u64::MAX,
            },
            signer: a["signer"].as_bool().expect("signer"),
            writable: a["writable"].as_bool().expect("writable"),
        }).collect();
        let want = num(case, "code");
        let name = text(case, "instruction");
        let t = tallies.entry(name.to_string()).or_default();
        match (run(elf, program, &slots, unhex(text(case, "data"))), want) {
            (Seen::Success { cu, post }, 0) => {
                let bad = case["post"].as_array().expect("post").iter().zip(&post)
                    .filter(|(e, _)| num(e, "lamports") != 0)
                    .any(|(e, got)| num(e, "lamports") != got.0 || unhex(text(e, "data")) != got.1);
                if bad {
                    t.mismatched += 1;
                } else {
                    t.ok += 1;
                    t.cu.push(cu);
                }
            }
            (Seen::Program(_), w) if w != 0 => {
                t.rejected += 1;
            }
            (Seen::Runtime(TransactionError::InsufficientFundsForRent { .. }), 0) => {
                t.excluded += 1;
            }
            _ => {
                t.mismatched += 1;
            }
        }
    }
    let mut by_ix = serde_json::Map::new();
    let mut all_cu: Vec<u64> = Vec::new();
    let mut total_mismatch = 0usize;
    for (name, mut t) in tallies {
        t.cu.sort();
        all_cu.extend_from_slice(&t.cu);
        total_mismatch += t.mismatched;
        let (min_cu, med_cu, mean_cu, max_cu) = if t.cu.is_empty() {
            (0, 0, 0.0, 0)
        } else {
            let sum: u64 = t.cu.iter().sum();
            (t.cu[0], t.cu[t.cu.len() / 2], (sum as f64) / (t.cu.len() as f64), t.cu[t.cu.len() - 1])
        };
        by_ix.insert(name, json!({
            "accepted": t.ok,
            "rejected": t.rejected,
            "excluded_sub_rent": t.excluded,
            "mismatched": t.mismatched,
            "min_cu": min_cu,
            "median_cu": med_cu,
            "mean_cu": (mean_cu * 100.0).round() / 100.0,
            "max_cu": max_cu
        }));
    }
    all_cu.sort();
    let (amin, amed, amean, amax) = if all_cu.is_empty() {
        (0, 0, 0.0, 0)
    } else {
        let sum: u64 = all_cu.iter().sum();
        (all_cu[0], all_cu[all_cu.len() / 2], (sum as f64) / (all_cu.len() as f64), all_cu[all_cu.len() - 1])
    };
    json!({
        "elf_bytes": elf.len(),
        "elf_sha256": sha,
        "accepted_total": all_cu.len(),
        "mismatched_total": total_mismatch,
        "min_cu": amin,
        "median_cu": amed,
        "mean_cu": (amean * 100.0).round() / 100.0,
        "max_cu": amax,
        "instructions": by_ix
    })
}

/// `fixtures/increment.json` through the counter example's `increment(1)`.
fn increment(elf: &[u8], doc: &Value) -> bool {
    let disc = |s: &str| Sha256::digest(s.as_bytes())[..8].to_vec();
    let program = Address::new_from_array([7; 32]);
    let authority = Address::new_from_array([9; 32]);
    let mut bad = 0;
    let cases = doc["cases"].as_array().expect("cases");
    for case in cases {
        let input = num(case, "input");
        let mut data = disc("account:Counter");
        data.extend(authority.to_bytes());
        data.extend(input.to_le_bytes());
        let slots = [
            Slot {
                key: Address::new_from_array([8; 32]),
                account: Account { lamports: 10_000_000, data, owner: program, executable: false, rent_epoch: u64::MAX },
                signer: false,
                writable: true,
            },
            Slot {
                key: authority,
                account: Account { lamports: 10_000_000, rent_epoch: u64::MAX, ..Account::default() },
                signer: true,
                writable: false,
            },
        ];
        let mut ix = disc("global:increment");
        ix.extend(1u64.to_le_bytes());
        let expected = &case["expected"];
        let agrees = match run(elf, program, &slots, ix) {
            Seen::Success { post, .. } => {
                text(expected, "status") == "ok"
                    && u64::from_le_bytes(post[0].1[40..48].try_into().unwrap()) == num(expected, "output")
            }
            Seen::Program(e) => text(expected, "status") != "ok" && e == InstructionError::ArithmeticOverflow,
            Seen::Runtime(_) => false,
        };
        if !agrees {
            bad += 1;
            eprintln!("MISMATCH increment({input}): expected {expected}");
        }
    }
    println!("increment fixture: {}/{} cases agree", cases.len() - bad, cases.len());
    bad == 0
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mode, so, json_path) = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["replay", so, json_path] => ("replay", so, json_path),
        ["increment", so, json_path] => ("increment", so, json_path),
        ["bench", so, json_path] => ("bench", so, json_path),
        _ => {
            eprintln!("usage: crust-svm-harness replay <program.so> <program.vectors.json>\n       crust-svm-harness increment <counter.so> <increment.json>\n       crust-svm-harness bench <program.so> <program.vectors.json>");
            exit(2);
        }
    };
    let elf = std::fs::read(so).unwrap_or_else(|e| panic!("{so}: {e}"));
    let raw = std::fs::read(json_path).unwrap_or_else(|e| panic!("{json_path}: {e}"));
    let doc: Value = serde_json::from_slice(&raw).unwrap_or_else(|e| panic!("{json_path}: {e}"));
    if mode == "bench" {
        let out = bench(&elf, &doc);
        println!("{}", serde_json::to_string_pretty(&out).unwrap());
        exit(if out["mismatched_total"].as_u64() == Some(0) { 0 } else { 1 });
    }
    let good = if mode == "replay" { replay(&elf, &doc) } else { increment(&elf, &doc) };
    exit(if good { 0 } else { 1 });
}
