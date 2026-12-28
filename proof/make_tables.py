# SPDX-License-Identifier: MIT
# Copyright (c) 2026 dIHlHIb
# Developed with AI assistance.
"""Copy the C tables into proof/Root/Tables.lean, or compare with --check.

A binary64 constant becomes a pair (m, e) with value m * 2^e.
"""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent.parent
src = root / "src/binary32/rootn"


def dyadic(text):
    x = float.fromhex(text)
    num, den = x.as_integer_ratio()
    e = -(den.bit_length() - 1)
    while num and num % 2 == 0:
        num, e = num // 2, e + 1
    return f"⟨{num}, {e}⟩" if num else "⟨0, 0⟩"


def body(text, name):
    return re.search(re.escape(name) + r"\[[^=]*= *\{(.*?)\};", text, re.S).group(1)


def wrap(items, width=96):
    lines, line = [], "  "
    for item in items:
        if len(line) + len(item) > width:
            lines.append(line.rstrip())
            line = "  "
        line += item + ", "
    return "\n".join(lines + [line.rstrip(", ")])


tab = (src / "rootnf_tables.h").read_text()
exact = (src / "exact_table.h").read_text()
HEX = r"-?0x[0-9a-f.]+p[+-]?\d+"
out = ["/- SPDX-License-Identifier: MIT", "   Copyright (c) 2026 dIHlHIb",
       "   Generated from the C headers by proof/make_tables.py. -/", "import Root.Float", "",
       "namespace Root", ""]
for lean, c, pairs in (("logInv", "LOG_INV", 1), ("logT", "LOG_T", 2), ("expT", "EXP_T", 2),
                       ("logP", "LOGP", 1), ("expQ", "EXPQ", 1)):
    xs = re.findall(HEX, body(tab, c))[::pairs]
    out += [f"def {lean} : Array Dbl := #[", wrap([dyadic(x) for x in xs]) + "]", ""]
for lean, c in (("rootKeys", "root_keys"), ("rootOdds", "root_odds")):
    xs = [int(x, 0) for x in re.findall(r"0x[0-9a-f]+|\d+", body(exact, c))]
    assert len(xs) == 512
    out += [f"def {lean} : Array Nat := #[", wrap([str(x) for x in xs]) + "]", ""]
text = "\n".join(out + ["end Root", ""])
path = root / "proof/Root/Tables.lean"
if "--check" in sys.argv:
    sys.exit(None if path.read_text() == text else "Tables.lean differs from the C headers")
path.write_text(text)
