"""The algorithm of Eqs. (31)-(41), from m = a = n = .25: on Sampson's data (Figure 5), the estimate of
rho after a number of cycles; on random digraphs with four nodes, most of which have no maximum
likelihood estimates, how fast the likelihood equations are approached."""
import numpy as np

from data import SAMPSON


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
        rest = ratio(np.float64(g * (g - 1) / 2 - mutual), a.sum() + n.sum() / 2)
        m, a, n = m * h, a * rest, n * rest
        r = np.where(off, m + a + a.T + n, 1)
        m, a, n = m / r, a / r, n / r
        if k in checkpoints:
            p = m + a
            error = max(abs(p.sum(1) - out).max(), abs(p.sum(0) - into).max(), abs(m.sum() / 2 - mutual))
            yield k, m, a, n, error


if __name__ == "__main__":
    print("Sampson's data\ncycles      rho   largest error in the likelihood equations")
    for k, m, a, n, error in run(SAMPSON, (10, 20, 30, 40, 60, 100, 1000)):
        rho = np.log(m[2, 1] * n[2, 1] / (a[2, 1] * a[1, 2]))
        print(f"{k:6d} {rho:8.4f}   {error:.1e}")
    rng = np.random.default_rng(1981)
    worst = {}
    for _ in range(25):
        x = rng.integers(0, 2, (4, 4)) * ~np.eye(4, dtype=bool)
        for k, *_, error in run(x, (30, 300, 3000)):
            worst[k] = max(worst.get(k, 0), error)
    print("25 random digraphs with four nodes\ncycles   largest error in the likelihood equations")
    for k, error in worst.items():
        print(f"{k:6d}   {error:.1e}")
