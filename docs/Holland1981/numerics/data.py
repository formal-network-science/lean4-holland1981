"""The digraphs of the paper, read from the Lean definitions, and the statistics of Section 1."""
import re
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3] / "Holland1981"


def matrices(text):
    """The 0-1 matrices written as `!![...]` in a Lean source."""
    out = []
    for body in re.findall(r"!!\[([01,;\s]+)\]", text):
        out.append(np.array([[int(c) for c in row.split(",")] for row in body.split(";")]))
    return out


SAMPSON = next(m for m in matrices((ROOT / "Defs.lean").read_text()) if m.shape == (18, 18))
FIGURE3 = [m for m in matrices((ROOT / "Simulation.lean").read_text()) if m.shape == (10, 10)]


def statistics(x):
    """M, the mean degree, V(in), V(out), and the null expected values of Eqs. (6) and (7)."""
    g = len(x)
    out, into = x.sum(1), x.sum(0)
    mutual, mean = int((x * x.T).sum()) // 2, x.sum() / g
    v_in, v_out = into.var(), out.var()
    e_mutual = g * mean**2 / (2 * (g - 1)) - g * v_out / (2 * (g - 1) ** 2)
    e_v_in = mean - mean**2 / (g - 1) - (g - 2) * v_out / (g - 1) ** 2
    return mutual, mean, v_in, v_out, e_mutual, e_v_in


if __name__ == "__main__":
    print("digraph       M    mean   V(in)  V(out)  E(M|out)  E(V(in)|out)")
    for name, x in [(f"Fig. 3 ({k + 1})", m) for k, m in enumerate(FIGURE3)] + [("Fig. 5", SAMPSON)]:
        m, mean, vi, vo, em, ev = statistics(x)
        print(f"{name:10s} {m:4d} {mean:7.3f} {vi:7.3f} {vo:7.3f} {em:9.4f} {ev:13.4f}")
