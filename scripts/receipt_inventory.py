#!/usr/bin/env python3
"""Inventory a local Crust-SVM build receipt without executing any supplied code."""
import argparse
import hashlib
import json
from pathlib import Path

CHECKS = frozenset(('core-wellformed', 'target-wellformed', 'optimizer-certificate',
                    'spill-free', 'machine-refinement', 'elf-image'))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory(receipt, source, core, elf):
    checks = receipt.get('checks')
    if receipt.get('schema') != 'crust-svm/receipt/v1':
        raise ValueError('unsupported receipt schema')
    if not isinstance(checks, dict) or set(checks) != CHECKS:
        raise ValueError('unexpected build-check inventory')
    if any(v is not True for v in checks.values()):
        raise ValueError('receipt records a failed or unknown build check')
    if not isinstance(receipt.get('obligations'), list) or not all(isinstance(x, str) and x for x in receipt['obligations']):
        raise ValueError('invalid obligation inventory')
    for name, path in [('source', source), ('core', core), ('elf', elf)]:
        if sha(path) != receipt[name]['sha256']:
            raise ValueError(f'{name} digest mismatch')
    if elf.stat().st_size != receipt['elf']['bytes']:
        raise ValueError('ELF size mismatch')
    return {'schema': 'crust-svm/evidence-inventory/v1', 'program': receipt['program'],
            'compiler_reported': receipt['compiler'], 'artifact_identity': 'matched',
            'build_checks_reported': sorted(checks), 'obligations_listed': receipt['obligations'],
            'proof_validity': 'not_checked', 'runtime_replay': 'not_run',
            'source_sha256': sha(source), 'core_sha256': sha(core), 'elf_sha256': sha(elf),
            'elf_bytes': elf.stat().st_size}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('receipt', 'source', 'core', 'elf'):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    try:
        report = inventory(json.loads(a.receipt.read_text()), a.source, a.core, a.elf)
    except (OSError, UnicodeError, ValueError, KeyError, TypeError) as exc:
        p.exit(1, f'inventory failed: {exc}\n')
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()
