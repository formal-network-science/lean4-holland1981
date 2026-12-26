"""The p1 distribution fitted to Sampson's data (Figure 5): Tables 4 to 7, Figure 6 and the likelihood
ratio. The column of node 1 is zero, so its attractiveness is minus infinity and no tie into it is
possible; the other parameters solve the likelihood equations by Newton's method."""
import numpy as np
from scipy.optimize import root

from data import SAMPSON as X

G = len(X)
OFF = ~np.eye(G, dtype=bool)


def tables(rho, theta, alpha, beta):
    e = np.exp(theta + alpha[:, None] + beta[None, :])
    k = 1 + e + e.T + np.exp(rho) * e * e.T
    return [np.where(OFF, z, 0) for z in (np.exp(rho) * e * e.T / k, e / k, 1 / k)]


def fit(reciprocity=True, productivity=True):
    """The estimates, with rho = 0 or alpha = 0 imposed when the argument is false. The beta_j of the
    nodes other than node 1 have sum zero."""

    def unpack(v):
        alpha = np.append(v[2:G + 1], -v[2:G + 1].sum())
        beta = np.concatenate([[-np.inf], v[G + 1:], [-v[G + 1:].sum()]])
        return v[0], v[1], alpha, beta

    def equations(v):
        rho, theta, alpha, beta = unpack(v)
        m, a, _ = tables(rho, theta, alpha, beta)
        p = m + a
        return np.concatenate([
            [m.sum() / 2 - (X * X.T).sum() / 2 if reciprocity else rho, p.sum() - X.sum()],
            (p.sum(1) - X.sum(1))[:G - 1] if productivity else alpha[:G - 1],
            (p.sum(0) - X.sum(0))[1:G - 1]])

    start = np.zeros(2 * G - 1)
    start[1] = -1.5
    solution = root(equations, start, tol=1e-13)
    assert abs(equations(solution.x)).max() < 1e-9
    return unpack(solution.x)


def log_likelihood(parameters):
    m, a, n = tables(*parameters)
    upper = np.triu(OFF)
    value = np.where(X * X.T == 1, m, np.where(X == 1, a, np.where(X.T == 1, a.T, n)))
    return np.log(value[upper]).sum()


if __name__ == "__main__":
    np.set_printoptions(precision=3, suppress=True, linewidth=120)
    full, no_rho = fit(), fit(reciprocity=False)
    print(f"rho {full[0]:.5f}  theta {full[1]:.5f}  odds ratio {np.exp(full[0]):.3f}")
    print("alpha", full[2], "\nbeta ", full[3])
    print(f"likelihood ratio statistic {2 * (log_likelihood(full) - log_likelihood(no_rho)):.4f}")
    print(f"beta_16 - beta_18: H3 {full[3][15] - full[3][17]:.4f}, "
          f"rho = 0 {no_rho[3][15] - no_rho[3][17]:.4f}, "
          f"rho = 0 and alpha = 0 {(lambda b: b[15] - b[17])(fit(False, False)[3]):.4f}")
    m, a, _ = tables(*full)
    p = m + a
    residual = np.where(OFF, X - p, 0)
    print("100 p, truncated (Table 4):")
    print(np.floor(100 * p + 1e-9).astype(int))
    for t in (0.9, 0.7):
        cells = [(int(i) + 1, int(j) + 1, float(round(residual[i, j], 4))) for i, j in np.argwhere(residual > t)]
        print(f"residuals above {t}: {len(cells)} of {X.sum()} ties", cells if t == 0.9 else "")
    near = [(int(i) + 1, int(j) + 1, float(round(residual[i, j], 4)))
            for i, j in np.argwhere(abs(residual - 0.7) < 0.01)]
    print("residuals near .70:", near)
    digits = np.floor(10 * residual[X == 1] + 1e-9).astype(int)
    print("ties by the first digit of the residual, 9 to 5 (Table 6):", [int((digits == d).sum()) for d in range(9, 4, -1)])
    print(f"smallest residual {residual.min():.4f}")
    mutual = (X * X.T).sum() / 2
    asymmetric = X.sum() - 2 * mutual
    null = G * (G - 1) / 2 - mutual - asymmetric
    odds = 4 * mutual * null / asymmetric**2
    print(f"Eq. (66): M A N = {mutual:.0f} {asymmetric:.0f} {null:.0f}, odds ratio {odds:.4f}, rho {np.log(odds):.4f}")
