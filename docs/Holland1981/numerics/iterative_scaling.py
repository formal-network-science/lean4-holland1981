"""The algorithm of Eqs. (31)-(41), from m = a = n = .25: on Sampson's data (Figure 5), the estimate of
rho after a number of cycles, and the numbers of cycles that give the printed Tables 4 and 7; on random
digraphs with four nodes, most of which have no maximum likelihood estimates, how fast the likelihood
equations are approached."""
import re

import numpy as np

from data import ROOT, SAMPSON

LEAN = (ROOT / "Sampson.lean").read_text(encoding="utf-8")


def ratio(target, value):
    """target / value, and 0 when the target is 0."""
    return np.divide(target, value, out=np.zeros_like(value), where=target > 0)


def run(x, checkpoints):
    """The arrays m, a, n after each of the given numbers of cycles, with the largest error in the
    likelihood equations."""
    g = len(x)
    off = ~np.eye(g, dtype=bool)
    out, into, edges, mutual = x.sum(1), x.sum(0), x.sum(), (x * x.T).sum() / 2
    m = a = n = np.where(off, 0.25, 0.0)
    for k in range(1, max(checkpoints) + 1):
        for target, axis in ((out, 1), (into, 0)):
            f = ratio(target, (m + a).sum(axis))
            rest = ratio(np.float64(g * (g - 1) - edges), (a + n).sum())
            side = f[:, None] if axis else f[None, :]
            m, a, n = m * np.sqrt(np.outer(f, f)), a * np.sqrt(side * rest), n * rest
        h = ratio(np.float64(mutual), m.sum() / 2)
        pairs = g * (g - 1) / 2
        rest = ratio(np.float64(pairs - mutual), pairs - m.sum() / 2)
        m, a, n = m * h, a * rest, n * rest
        r = np.where(off, m + a + a.T + n, 1)
        m, a, n = m / r, a / r, n / r
        if k in checkpoints:
            p = m + a
            error = max(abs(p.sum(1) - out).max(), abs(p.sum(0) - into).max(), abs(m.sum() / 2 - mutual))
            yield k, m, a, n, error


def printed(name):
    """The numbers of a table of the paper, from its definition in Lean."""
    body = re.search(rf"def {name}\b.*?!!?\[(.*?)\]", LEAN, re.S).group(1)
    return np.array([float(v) for v in re.split(r"[,;\s]+", body.strip())])


def parameters(m, a, n):
    """rho, theta, the alpha_i and the beta_j for j > 1, from the arrays; beta_1 is minus infinity."""
    g = len(m)
    rows = [(i, j) for i in range(g) for j in range(1, g) if i != j]
    design = np.zeros((len(rows), 2 * g))
    for k, (i, j) in enumerate(rows):
        design[k, i] = design[k, g + j] = 1
    solution = np.linalg.lstsq(design, np.log([a[e] / n[e] for e in rows]), rcond=None)[0]
    u, v = solution[:g], solution[g + 1:]
    rho = np.log(m[1, 2] * n[1, 2] / (a[1, 2] * a[2, 1]))
    return rho, u.mean() + v.mean(), u - u.mean(), v - v.mean()


if __name__ == "__main__":
    print("Sampson's data\ncycles      rho   largest error in the likelihood equations")
    for k, m, a, n, error in run(SAMPSON, (10, 20, 30, 40, 60, 100, 1000)):
        print(f"{k:6d} {parameters(m, a, n)[0]:8.4f}   {error:.1e}")
    table4, alpha, beta = printed("table4").reshape(18, 18), printed("table7Alpha"), printed("table7Beta")[1:]
    fits4, fits7 = [], []
    for k, m, a, n, _ in run(SAMPSON, range(1, 101)):
        if (np.floor(100 * (m + a) + 1e-9) == table4).all():
            fits4.append(k)
        values = np.concatenate([np.atleast_1d(v) for v in parameters(m, a, n)])
        if abs(np.round(values, 2) - np.concatenate([[3.14, -2.50], alpha, beta])).max() < 1e-9:
            fits7.append(k)
    print("cycles after which Table 7 is the estimates, rounded:", fits7)
    print("cycles after which Table 4 is 100 p, truncated:", fits4)
    rng = np.random.default_rng(1981)
    worst = {}
    for _ in range(25):
        x = rng.integers(0, 2, (4, 4)) * ~np.eye(4, dtype=bool)
        for k, *_, error in run(x, (30, 300, 3000)):
            worst[k] = max(worst.get(k, 0), error)
    print("25 random digraphs with four nodes\ncycles   largest error in the likelihood equations")
    for k, error in worst.items():
        print(f"{k:6d}   {error:.1e}")
