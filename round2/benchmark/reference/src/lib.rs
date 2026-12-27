//! Independent Rust implementation of examples/*.crust at the pinned baseline.
//! Raw aligned Solana input ABI, no SDK, allocator, CPI, RPC, or syscalls.
//! Validation order follows Frontend/Elab.lean and Lower.lean, including duplicate rejection.
#![no_std]
#![allow(dead_code)]

#[cfg(not(any(feature = "counter", feature = "vault", feature = "ledger", feature = "pool")))]
compile_error!("select exactly one reference program feature");
#[cfg(any(
    all(feature = "counter", any(feature = "vault", feature = "ledger", feature = "pool")),
    all(feature = "vault", any(feature = "ledger", feature = "pool")),
    all(feature = "ledger", feature = "pool")
))]
compile_error!("select exactly one reference program feature");

type R<T = ()> = Result<T, u64>;
const ARITH: u64 = 0x1800000000;
const KEYS: u64 = 0xb00000000;
const DUP: u64 = 0xc00000000;
const DATA: u64 = 0x400000000;
const IX: u64 = 0x300000000;
const MAX: u64 = 4294967295;

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }

#[derive(Clone, Copy)]
struct A(*mut u8);
impl A {
    #[inline(always)]
    fn get(self, w: usize) -> u64 { unsafe { self.0.add(8 * w).cast::<u64>().read() } }
    #[inline(always)]
    fn set(self, w: usize, v: u64) { unsafe { self.0.add(8 * w).cast::<u64>().write(v) } }
    #[inline(always)]
    fn flag(self, n: usize) -> u8 { unsafe { self.0.add(n).read() } }
    fn key_eq(self, w: usize, b: A, bw: usize) -> bool {
        (0..4).all(|i| self.get(w + i) == b.get(bw + i))
    }
    fn key_copy(self, w: usize, b: A, bw: usize) {
        for i in 0..4 { self.set(w + i, b.get(bw + i)); }
    }
    fn writable(self) -> R { need(self.flag(2) != 0, 3006) }
    fn signer(self) -> R { need(self.flag(1) != 0, 3010) }
    fn state(self, program: A, size: u64, disc: u64, init: bool, writable: bool) -> R {
        if writable { self.writable()?; }
        need(self.key_eq(5, program, 0), 3007)?;
        need(self.get(10) == size, 3003)?;
        need(self.get(11) == if init { 0 } else { disc }, if init { 3000 } else { 3002 })?;
        if init {
            self.set(11, disc);
            for i in 0..((size as usize - 8) / 8) { self.set(12 + i, 0); }
        }
        Ok(())
    }
    fn clock(self) -> R {
        // SysvarC1ock11111111111111111111111111111111, little-endian key words.
        for (i, word) in CLOCK.iter().enumerate() { need(self.get(1 + i) == *word, 3015)?; }
        Ok(())
    }
}
#[inline(always)]
fn need(b: bool, e: u64) -> R { if b { Ok(()) } else { Err(e) } }
#[inline(always)]
fn add(a: u64, b: u64) -> R<u64> { a.checked_add(b).ok_or(ARITH) }
#[inline(always)]
fn sub(a: u64, b: u64) -> R<u64> { a.checked_sub(b).ok_or(ARITH) }
#[inline(always)]
fn mul(a: u64, b: u64) -> R<u64> { a.checked_mul(b).ok_or(ARITH) }
#[inline(always)]
fn div(a: u64, b: u64) -> R<u64> { a.checked_div(b).ok_or(ARITH) }
fn pay(src: A, dst: A, amount: u64) -> R {
    // Match Elab.moveLamports: source store precedes destination checked addition.
    src.set(9, sub(src.get(9), amount)?);
    dst.set(9, add(dst.get(9), amount)?);
    Ok(())
}

include!("discriminators.rs");

fn header(ix: A, count: usize, want: usize, args: usize) -> R<A> {
    need(count == want, KEYS)?;
    need(ix.get(0) == 8 + 8 * args as u64, IX)?;
    Ok(A(unsafe { ix.0.add(16 + 8 * args) }))
}

fn counter(a: &[A; 4], n: usize, ix: A) -> R {
    let d = ix.get(1);
    if d == INITIALIZE {
        let p = header(ix, n, 2, 0)?;
        a[0].state(p, 48, COUNTER, true, true)?;
        a[1].signer()?;
        a[0].key_copy(12, a[1], 1);
    } else if d == INCREMENT {
        let p = header(ix, n, 2, 1)?;
        a[0].state(p, 48, COUNTER, false, true)?;
        a[1].signer()?;
        need(a[0].key_eq(12, a[1], 1), 6000)?;
        a[0].set(16, add(a[0].get(16), ix.get(2))?);
    } else { return Err(IX); }
    Ok(())
}

fn vault(a: &[A; 4], n: usize, ix: A) -> R {
    let d = ix.get(1);
    if d == OPEN {
        let p = header(ix, n, 3, 1)?;
        a[0].state(p, 56, VAULT, true, true)?;
        a[1].signer()?; a[2].clock()?;
        need(ix.get(2) <= add(a[2].get(15), 126144000)?, 6003)?;
        a[0].key_copy(12, a[1], 1); a[0].set(17, ix.get(2));
    } else if d == RECORD_DEPOSIT {
        let p = header(ix, n, 1, 1)?;
        a[0].state(p, 56, VAULT, false, true)?;
        need(ix.get(2) > 0, 6004)?;
        a[0].set(16, add(a[0].get(16), ix.get(2))?);
        need(add(a[0].get(16), 1280640)? <= a[0].get(9), 6002)?;
    } else if d == WITHDRAW {
        let p = header(ix, n, 4, 1)?;
        a[0].state(p, 56, VAULT, false, true)?;
        a[1].signer()?; a[2].writable()?; a[3].clock()?;
        need(a[0].key_eq(12, a[1], 1), 6000)?;
        need(a[3].get(15) >= a[0].get(17), 6001)?;
        let amount = ix.get(2);
        need(amount <= a[0].get(16), 6002)?;
        a[0].set(16, sub(a[0].get(16), amount)?);
        pay(a[0], a[2], amount)?;
    } else if d == SHUT {
        let p = header(ix, n, 3, 0)?;
        a[0].state(p, 56, VAULT, false, true)?;
        a[1].signer()?; a[2].writable()?;
        need(a[0].key_eq(12, a[1], 1), 6000)?;
        need(a[0].get(16) == 0, 6002)?;
        pay(a[0], a[2], a[0].get(9))?;
        a[0].set(11, u64::MAX);
    } else { return Err(IX); }
    Ok(())
}

fn ledger(a: &[A; 4], n: usize, ix: A) -> R {
    let d = ix.get(1);
    if d == CREATE_MINT {
        let p = header(ix, n, 2, 1)?;
        a[0].state(p, 56, MINT, true, true)?;
        a[1].signer()?;
        a[0].key_copy(12, a[1], 1); a[0].set(17, ix.get(2));
    } else if d == OPEN_HOLDING {
        let p = header(ix, n, 3, 0)?;
        a[0].state(p, 80, HOLDING, true, true)?;
        a[1].state(p, 56, MINT, false, false)?;
        a[2].signer()?;
        a[0].key_copy(12, a[1], 1); a[0].key_copy(16, a[2], 1);
    } else if d == MINT_TO {
        let p = header(ix, n, 3, 1)?;
        a[0].state(p, 56, MINT, false, true)?;
        a[1].state(p, 80, HOLDING, false, true)?;
        a[2].signer()?;
        need(a[0].key_eq(12, a[2], 1), 6000)?;
        need(a[1].key_eq(12, a[0], 1), 6002)?;
        let amount = ix.get(2);
        need(amount <= sub(a[0].get(17), a[0].get(16))?, 6003)?;
        a[0].set(16, add(a[0].get(16), amount)?);
        a[1].set(20, add(a[1].get(20), amount)?);
    } else if d == TRANSFER {
        let p = header(ix, n, 3, 1)?;
        a[0].state(p, 80, HOLDING, false, true)?;
        a[1].state(p, 80, HOLDING, false, true)?;
        a[2].signer()?;
        need(a[0].key_eq(16, a[2], 1), 6001)?;
        need(a[0].key_eq(12, a[1], 12), 6002)?;
        let amount = ix.get(2);
        need(amount <= a[0].get(20), 6004)?;
        a[0].set(20, sub(a[0].get(20), amount)?);
        a[1].set(20, add(a[1].get(20), amount)?);
    } else { return Err(IX); }
    Ok(())
}

fn pool(a: &[A; 4], n: usize, ix: A) -> R {
    let d = ix.get(1);
    if d == CREATE {
        let p = header(ix, n, 2, 2)?;
        a[0].state(p, 56, POOL, true, true)?;
        a[1].signer()?;
        let (x, y) = (ix.get(2), ix.get(3));
        need(x > 0 && y > 0, 6003)?;
        need(x <= MAX && y <= MAX, 6001)?;
        a[0].key_copy(12, a[1], 1); a[0].set(16, x); a[0].set(17, y);
    } else if d == SWAP_X_FOR_Y {
        let p = header(ix, n, 3, 2)?;
        a[0].state(p, 56, POOL, false, true)?;
        a[1].state(p, 56, TRADER, false, true)?;
        a[2].signer()?;
        need(a[1].key_eq(12, a[2], 1), 6000)?;
        need(a[0].get(16) > 0, 6003)?;
        let dx = ix.get(2);
        need(dx <= sub(MAX, a[0].get(16))?, 6001)?;
        let dy = div(mul(a[0].get(17), dx)?, add(a[0].get(16), dx)?)?;
        need(dy >= ix.get(3), 6002)?;
        a[1].set(16, sub(a[1].get(16), dx)?);
        a[0].set(16, add(a[0].get(16), dx)?);
        a[0].set(17, sub(a[0].get(17), dy)?);
        a[1].set(17, add(a[1].get(17), dy)?);
    } else { return Err(IX); }
    Ok(())
}

// Solana guarantees the serialized buffer, alignment and backing memory. As in the baseline,
// reject oversized account counts, duplicates and lengths before instruction dispatch.
unsafe fn process(input: *mut u8) -> R {
    let count = A(input).get(0) as usize;
    let slots = if cfg!(feature = "counter") { 2 } else if cfg!(feature = "vault") { 4 } else { 3 };
    need(count <= slots, KEYS)?;
    let mut accounts = [A(core::ptr::null_mut()); 4];
    let mut cursor = input.add(8);
    for a in accounts.iter_mut().take(count) {
        *a = A(cursor);
        need((*a).flag(0) == 255, DUP)?;
        let len = (*a).get(10);
        need(len <= 10485760, DATA)?;
        cursor = cursor.add(((len + 10343) & !7) as usize);
    }
    let ix = A(cursor);
    #[cfg(feature = "counter")] { return counter(&accounts, count, ix); }
    #[cfg(feature = "vault")] { return vault(&accounts, count, ix); }
    #[cfg(feature = "ledger")] { return ledger(&accounts, count, ix); }
    #[cfg(feature = "pool")] { return pool(&accounts, count, ix); }
    #[allow(unreachable_code)] Err(IX)
}

/// # Safety
/// `input` must be the runtime-owned aligned Solana serialized input buffer.
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    process(input).err().unwrap_or(0)
}
