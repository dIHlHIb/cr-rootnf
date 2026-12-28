#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 dIHlHIb
# Developed with AI assistance.
"""Compare the Lean model of cr_rootnf (proof/Root/Model.lean) with the C function.

usage: model_check.py MODEL_COMMAND...   (reads lines "x n", prints four words each)
"""
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent.parent
src = root / "src/binary32/rootn"
rng = random.Random(1)
count = int(os.environ.get("ROOTNF_MODEL_CASES", "3000"))


def cases():
    special = [0, 1, 0x7fffff, 0x800000, 0x3f7fffff, 0x3f800000, 0x3f800001, 0x40000000,
               0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fc00000]
    degrees = [0, 1, 3, 4, -2, -3, 2**32 - 1, 2**32, -2**32, 1 - 2**32, 2**63 - 1, -2**63]
    for x in special:
        for s in (0, 1 << 31):
            for n in degrees:
                yield x | s, n
    for line in (src / "rootnf.wc").read_text().splitlines():
        part = line.split("#")[0].replace(",", " ").split()
        if len(part) >= 2 and rng.random() < 0.1:
            import struct
            yield struct.unpack("<I", struct.pack("<f", float.fromhex(part[0])))[0], int(part[1])
    for _ in range(count):
        n = rng.choice([1, -1]) * (rng.randrange(3, 40) if rng.random() < .5 else
                                   int(2 ** rng.uniform(1.6, 33)))
        yield rng.getrandbits(32), n
        yield rng.randrange(1, 1 << 23), n
        r = rng.randrange(3, 200)      # perfect powers and their neighbours
        k = rng.randrange(3, 8)
        if r ** k < 2 ** 24:
            import struct
            x = struct.unpack("<I", struct.pack("<f", float(r ** k)))[0]
            yield x + rng.choice([0, 0, 1, -1]), k


# x^(1/2) and 1/x belong to the platform and are not modelled.
lines = [f"{x:x} {n}" for x, n in cases() if n not in (2, -1)]
text = "\n".join(lines) + "\n"
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / "driver"
    subprocess.run(shlex.split(os.environ.get("CC", "cc")) +
                   ["-O2", "-std=gnu11", "-ffp-contract=off", "-frounding-math", "-fno-math-errno",
                    "-I", src, root / "tests/model_driver.c", src / "rootnf.c", "-lm", "-o", exe],
                   check=True)
    want = subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout
# Bound stack use in the Lean interpreter.
got = []
for start in range(0, len(lines), 2000):
    batch = "\n".join(lines[start:start+2000]) + "\n"
    proc = subprocess.run(sys.argv[1:], input=batch, stdout=subprocess.PIPE, text=True, check=True)
    got.extend(proc.stdout.splitlines())
want = want.splitlines()
assert len(want) == len(got) == len(lines)
bad = 0
for case, a, b in zip(lines, want, got):
    a, b = [list(map(int, t.split())) for t in (a, b)]
    if any(x != y and not (x & 0x7fffffff > 0x7f800000 < y & 0x7fffffff) for x, y in zip(a, b)):
        bad += 1
        if bad < 10:
            print("mismatch", case, [hex(x) for x in a], [hex(x) for x in b])
print(f"{len(lines)} inputs in four modes, {bad} mismatches")
sys.exit(bad != 0)
