#!/usr/bin/env python3
"""Change source, Core and ELF one at a time (on copies) and run the #24 inventory on each.

usage: mutate.py <receipt_inventory.py> <receipt> <source> <core> <elf> <workdir>
"""
import shutil
import subprocess
import sys
from pathlib import Path

helper, receipt, source, core, elf, work = map(Path, sys.argv[1:7])
work.mkdir(parents=True, exist_ok=True)


def replace_once(path, old, new):
    data = path.read_bytes()
    assert data.count(old) >= 1, (path.name, old)
    path.write_bytes(data.replace(old, new, 1))


def flip_byte(path):
    data = bytearray(path.read_bytes())
    data[len(data) // 2] ^= 1
    path.write_bytes(bytes(data))


cases = [
    ('unchanged', None, None, None),
    ('source', 0, lambda p: replace_once(p, b'require limit > 0', b'require limit > 1'),
     'source digest mismatch'),
    ('core', 1, flip_byte, 'core digest mismatch'),
    ('elf', 2, flip_byte, 'elf digest mismatch'),
]
ok = True
for name, index, change, expected in cases:
    d = work / name
    d.mkdir(exist_ok=True)
    paths = [d / p.name for p in (source, core, elf)]
    for original, copy in zip((source, core, elf), paths):
        shutil.copyfile(original, copy)
    if change:
        change(paths[index])
    r = subprocess.run([sys.executable, str(helper), str(receipt)] + [str(p) for p in paths],
                       capture_output=True, text=True)
    if expected:
        good = r.returncode == 1 and expected in r.stderr
        print(f'{name} changed: exit {r.returncode}: {r.stderr.strip()} -> {"detected" if good else "UNEXPECTED"}')
    else:
        good = r.returncode == 0
        print(f'{name}: exit {r.returncode} -> {"matched" if good else "UNEXPECTED"}')
    ok &= good
sys.exit(0 if ok else 1)
