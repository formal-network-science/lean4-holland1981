"""The algorithm of Eqs. (31)-(41) on Sampson's data (Figure 5), from m = a = n = .25: the estimate of rho
after a number of cycles, and how well the likelihood equations hold."""
import numpy as np

from data import SAMPSON as X

G = len(X)
OFF = ~np.eye(G, dtype=bool)
OUT, INTO, EDGES, MUTUAL = X.sum(1), X.sum(0), X.sum(), (X * X.T).sum() / 2


def ratio(target, value):
    """target / value, and 0 when the target is 0."""
    return np.where(target > 0, target / np.where(target > 0, value, 1), 0.0)


def cycle(m, a, n):
    for target, axis in ((OUT, 1), (INTO, 0)):
        f = ratio(target, (m + a).sum(axis))
        k = (G * (G - 1) - EDGES) / (a + n).sum()
        m, a, n = m * np.sqrt(np.outer(f, f)), a * np.sqrt((f[:, None] if axis else f[None, :]) * k), n * k
    h = MUTUAL / (m.sum() / 2)
    rest = (G * (G - 1) / 2 - MUTUAL) / (a.sum() + n.sum() / 2)
    m, a, n = m * h, a * rest, n * rest
    r = np.where(OFF, m + a + a.T + n, 1)
    return m / r, a / r, n / r


if __name__ == "__main__":
    m = a = n = np.where(OFF, 0.25, 0.0)
    print("cycles      rho   largest error in the likelihood equations")
    for k in range(1, 1001):
        m, a, n = cycle(m, a, n)
        if k in (10, 20, 30, 40, 60, 100, 1000):
            rho = np.log(m[2, 1] * n[2, 1] / (a[2, 1] * a[1, 2]))
            p = m + a
            error = max(abs(p.sum(1) - OUT).max(), abs(p.sum(0) - INTO).max(), abs(m.sum() / 2 - MUTUAL))
            print(f"{k:6d} {rho:8.4f}   {error:.1e}")
