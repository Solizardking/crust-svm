#!/usr/bin/env python3
"""One-command local rerun. Only synthetic local VM execution; never invokes Solana CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BASELINE = "227bdf925efd327585ab422a1485e68c552bdb52"
PROGRAMS = ("counter", "vault", "ledger", "pool")
FLAGS = ["--crate-type", "cdylib", "--edition", "2021", "--target", "sbpfv3-solana-solana",
         "--crate-name", "crust_equivalent_reference",
         "-C", "opt-level=3", "-C", "lto=yes", "-C", "codegen-units=1", "-C", "panic=abort",
         "-C", "overflow-checks=yes"]


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def command(args, cwd=None, env=None, capture=False):
    args = [str(x) for x in args]
    print("+ " + subprocess.list2cmdline(args), flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout.strip() if capture else None


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")


def elf_info(path):
    raw = path.read_bytes()
    if raw[:6] != b"\x7fELF\x02\x01":
        raise RuntimeError(f"{path}: expected little-endian ELF64")
    flags = struct.unpack_from("<I", raw, 48)[0]
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "eFlags": flags}


def check_discriminators():
    expected = ["// SHA-256 discriminators, derived only from literal account/instruction names."]
    groups = {"account": ["Counter", "Vault", "Mint", "Holding", "Pool", "Trader"],
              "global": ["initialize", "increment", "open", "record_deposit", "withdraw", "shut",
                         "create_mint", "open_holding", "mint_to", "transfer", "create", "swap_x_for_y"]}
    for tag, names in groups.items():
        for name in names:
            value = int.from_bytes(hashlib.sha256(f"{tag}:{name}".encode()).digest()[:8], "little")
            expected.append(f"const {name.upper()}: u64 = 0x{value:016x}; // {tag}:{name}")
    key = 0
    alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    for char in "SysvarC1ock11111111111111111111111111111111":
        key = key * 58 + alphabet.index(char)
    raw = key.to_bytes(32, "big")
    expected.append("const CLOCK: [u64; 4] = [" + ", ".join(
        f"0x{int.from_bytes(raw[i:i+8], 'little'):016x}" for i in range(0, 32, 8)) + "];")
    actual = (HERE / "reference/src/discriminators.rs").read_text(encoding="utf-8")
    if actual != "\n".join(expected) + "\n":
        raise RuntimeError("reference discriminators differ from their literal names")


def hardware():
    info = {"os": platform.platform(), "machine": platform.machine(), "logicalCpus": os.cpu_count(),
            "processor": platform.processor(), "python": sys.version}
    if os.name == "nt":
        # Explicit hardware properties only; no usernames, credentials, keys, or environment dump.
        try:
            raw = subprocess.check_output(["powershell", "-NoProfile", "-Command",
                "Get-CimInstance Win32_Processor | Select-Object Name,NumberOfCores,NumberOfLogicalProcessors | ConvertTo-Json -Compress"], text=True)
            info["cpu"] = json.loads(raw)
            raw = subprocess.check_output(["powershell", "-NoProfile", "-Command",
                "(Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory"], text=True)
            info["ramBytes"] = int(raw.strip())
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            info["hardwareNote"] = str(error)
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--platform-tools", type=Path, required=True,
                        help="extracted official anza-xyz/platform-tools v1.58 directory containing rust/ and llvm/")
    parser.add_argument("--baseline-root", type=Path, default=ROOT,
                        help="worktree at pinned baseline, or integration worktree preserving its production files")
    parser.add_argument("--cargo", default=shutil.which("cargo") or "cargo")
    parser.add_argument("--cargo-home", type=Path, help="optional existing dependency cache")
    parser.add_argument("--bash", default=shutil.which("bash") or "bash")
    parser.add_argument("--vcvars", type=Path,
                        help="optional Windows vcvars64.bat; load MSVC environment only in child processes")
    parser.add_argument("--skip-check", action="store_true",
                        help="reuse existing baseline artifacts; report will explicitly say check.sh was not rerun")
    parser.add_argument("--output", type=Path, default=HERE / "results/local")
    args = parser.parse_args()
    args.baseline_root = args.baseline_root.resolve()
    args.platform_tools = args.platform_tools.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    started = datetime.now(timezone.utc).isoformat()
    # Invalidate a previous completion marker immediately, even if this rerun fails during
    # preflight. Old per-program files must never make a failed rerun look complete.
    write_json(out / "run.json", {"schema": "crust-svm/benchmark-run/v1", "startedUtc": started,
                                  "baseline": BASELINE, "status": "preflight incomplete"})
    check_discriminators()
    # A changed production compiler or example invalidates this baseline comparison. Additions
    # in round2 are permitted so the command works in the integrated delivery worktree.
    revision = command(["git", "rev-parse", "HEAD"], cwd=args.baseline_root, capture=True)
    command(["git", "diff", "--exit-code", BASELINE, "--", "CrustSVM", "CrustSVM.lean", "Main.lean",
             "examples", "harness", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "Tests.lean", "scripts/check.sh"], cwd=args.baseline_root)
    rustc = args.platform_tools / "rust/bin" / ("rustc.exe" if os.name == "nt" else "rustc")
    llvm_strip = args.platform_tools / "llvm/bin" / ("llvm-strip.exe" if os.name == "nt" else "llvm-strip")
    if not llvm_strip.is_file():
        # The official Windows v1.58 archive ships llvm-objcopy, without llvm-strip.
        llvm_strip = args.platform_tools / "llvm/bin" / ("llvm-objcopy.exe" if os.name == "nt" else "llvm-objcopy")
    version = command([rustc, "-Vv"], capture=True)
    if not version.startswith("rustc 1.95.0-dev ") or "commit-hash: 1e20dd0d58d5fc0fda2a882f3638a337d51df93e" not in version:
        raise RuntimeError(f"expected the pinned Rust commit from platform-tools v1.58, got {version}")
    targets = command([rustc, "--print", "target-list"], capture=True)
    if "sbpfv3-solana-solana" not in targets.splitlines():
        raise RuntimeError("platform rustc lacks sbpfv3-solana-solana")
    env = os.environ.copy()
    env["PATH"] = str(rustc.parent) + os.pathsep + str(llvm_strip.parent) + os.pathsep + env["PATH"]
    host_env = os.environ.copy()
    if args.vcvars:
        if os.name != "nt":
            raise RuntimeError("--vcvars is only available on Windows")
        vcvars = args.vcvars.resolve()
        if not vcvars.is_file() or '"' in str(vcvars):
            raise RuntimeError("--vcvars must be an existing local batch file")
        # cmd.exe needs its native quote rules; Python's list2cmdline would insert backslashes
        # that cmd.exe treats as literal characters. Do not print the captured environment.
        vc_command = f'cmd.exe /d /s /c ""{vcvars}" >nul && set"'
        loaded = subprocess.run(vc_command, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                text=True, errors="replace")
        for line in loaded.stdout.splitlines():
            if "=" in line and not line.startswith("="):
                key, value = line.split("=", 1)
                host_env[key.upper()] = value
    if args.cargo_home:
        host_env["CARGO_HOME"] = str(args.cargo_home.resolve())
    cargo_path = Path(shutil.which(args.cargo) or args.cargo).resolve()
    host_env["PATH"] = str(cargo_path.parent) + os.pathsep + host_env["PATH"]
    if not args.skip_check:
        command([args.bash, "scripts/check.sh"], cwd=args.baseline_root, env=host_env)
    host_version = command([args.cargo, "--version"], cwd=HERE / "runner", env=host_env, capture=True)
    if not host_version.startswith("cargo 1.97.1 "):
        raise RuntimeError(f"expected host Cargo 1.97.1 matching harness/rust-toolchain.toml, got {host_version}")
    requested_rustc = host_env.get("RUSTC", "rustc")
    host_rustc_path = shutil.which(requested_rustc, path=host_env["PATH"])
    if not host_rustc_path:
        raise RuntimeError("host rustc was not found in the child build environment")
    host_rustc = command([host_rustc_path, "-Vv"], cwd=HERE / "runner", env=host_env, capture=True)
    if not host_rustc.startswith("rustc 1.97.1 "):
        raise RuntimeError(f"expected host Rust 1.97.1 matching harness/rust-toolchain.toml, got {host_rustc}")
    runner_env = host_env.copy()
    runner_env["CARGO_TARGET_DIR"] = str(HERE / "runner/target")
    command([args.cargo, "build", "--locked", "--manifest-path", HERE / "runner/Cargo.toml"], cwd=HERE / "runner", env=runner_env)
    runner = HERE / "runner/target/debug" / ("crust-equivalence-benchmark.exe" if os.name == "nt" else "crust-equivalence-benchmark")
    harness = args.baseline_root / "harness/target/debug" / ("crust-svm-harness.exe" if os.name == "nt" else "crust-svm-harness")
    manifest = {"schema": "crust-svm/benchmark-run/v1", "startedUtc": started,
                "baseline": BASELINE, "worktreeHead": revision, "platformTools": "v1.58",
                "platformToolsSource": "https://github.com/anza-xyz/platform-tools/releases/tag/v1.58",
                "rustc": version, "rustcSha256": digest(rustc), "llvmStripTool": llvm_strip.name,
                "llvmStripSha256": digest(llvm_strip),
                "hostCargo": host_version, "hostRustc": host_rustc, "hardware": hardware(), "compilerFlags": FLAGS,
                "windowsBuildTools": {key: host_env.get(key.upper()) for key in ["VCToolsVersion", "WindowsSDKVersion"]},
                "baselineCheckShRerun": not args.skip_check,
                "sourceHashes": {}, "programs": {}}
    source_files = [*sorted((HERE / "reference").rglob("*.rs")), HERE / "reference/Cargo.toml",
                    HERE / "runner/src/main.rs", HERE / "runner/Cargo.toml", HERE / "runner/Cargo.lock",
                    HERE / "platform-tools.json", HERE / "run.py"]
    manifest["sourceHashes"] = {str(p.relative_to(HERE)).replace("\\", "/"): digest(p) for p in source_files}
    for name in ["lean-toolchain", "lake-manifest.json", "harness/Cargo.lock", "harness/src/main.rs",
                 *[f"examples/{p}.crust" for p in PROGRAMS]]:
        manifest["sourceHashes"]["baseline/" + name] = digest(args.baseline_root / name)
    write_json(out / "run.json", manifest)
    for program in PROGRAMS:
        original_elf = args.baseline_root / f"build/{program}.so"
        source_vectors = args.baseline_root / f"build/{program}.vectors.json"
        source = json.loads(source_vectors.read_text(encoding="utf-8"))
        if source["elfSha256"] != digest(original_elf):
            raise RuntimeError(f"{program}: baseline ELF binding mismatch")
        reference_elf = out / f"{program}.rust.so"
        cmd = [rustc, *FLAGS, "--cfg", f'feature="{program}"',
               "src/lib.rs", "-o", reference_elf]
        command(cmd, cwd=HERE / "reference", env=env)
        # Same convention as cargo-build-sbf deployment artifacts: compare stripped ELF files.
        command([llvm_strip, "--strip-all", reference_elf])
        reference_info = elf_info(reference_elf)
        baseline_info = elf_info(original_elf)
        if reference_info["eFlags"] != 3 or baseline_info["eFlags"] != 3:
            raise RuntimeError(f"{program}: both programs must be SBPFv3")
        # This is a NEW artifact for a different program, never an assertion that the compiler
        # generated vectors for this ELF. Preserve every semantic case byte-for-byte as JSON.
        source["elfSha256"] = reference_info["sha256"]
        source["binding"] = {"kind": "explicit-reference-elf-binding/v1", "sourceVectorSha256": digest(source_vectors),
                             "sourceElfSha256": digest(original_elf),
                             "note": "Independent Rust reference; identical semantic cases, explicitly bound to its own ELF."}
        bound = out / f"{program}.rust.bound.vectors.json"
        write_json(bound, source)
        # Keep the unchanged official harness's hash check active for each ELF and its artifact.
        command([harness, "replay", original_elf, source_vectors])
        command([harness, "replay", reference_elf, bound])
        report = out / f"{program}.paired.json"
        command([runner, original_elf, source_vectors, reference_elf, bound, report])
        manifest["programs"][program] = {"baseline": baseline_info, "reference": reference_info,
            "sourceVectorsSha256": digest(source_vectors), "boundVectorsSha256": digest(bound),
            "reportSha256": digest(report), "command": [str(x) for x in cmd]}
        write_json(out / "run.json", manifest)
    render_summary(out)
    manifest["completedUtc"] = datetime.now(timezone.utc).isoformat()
    write_json(out / "run.json", manifest)


def render_summary(out):
    lines = ["| Program / instruction | Accepted | Rejected | Rent excluded | Mismatched | crust-svm CU min/max/upper median | rustc SBF CU min/max/upper median |",
             "|---|---:|---:|---:|---:|---|---|"]
    sizes = []
    for program in PROGRAMS:
        report = json.loads((out / f"{program}.paired.json").read_text(encoding="utf-8"))
        sizes.append(f"| {program} | {report['baseline']['elfBytes']} | {report['reference']['elfBytes']} |")
        for instruction, row in sorted(report["instructions"].items()):
            def cu(key):
                s = row[key]
                return "none" if s is None else f"{s['min']}/{s['max']}/{s['medianUpper']}"
            lines.append(f"| {program} / {instruction} | {row['accepted']} | {row['rejected']} | {row['excludedRent']} | {row['mismatched']} | {cu('baselineCu')} | {cu('referenceCu')} |")
    text = "\n".join(["| Program | crust-svm ELF bytes | rustc SBF stripped ELF bytes |", "|---|---:|---:|", *sizes, "", *lines, ""])
    (out / "summary.md").write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
