# Lehmann (1959): uniformly most powerful unbiased tests

**Source.** E. L. Lehmann, *Testing Statistical Hypotheses*, Wiley, New York, 1959, Chapter 4,
Theorem 3, p. 134. The text of the 1959 edition was not available. The statement follows Theorem
4.4.1 of E. L. Lehmann, J. P. Romano, *Testing Statistical Hypotheses*, 3rd edition, Springer,
2005, as it is reproduced in the literature, for a point null hypothesis.

**Statement.** In the exponential family with the density
`C(θ, ξ) exp (θ U(x) + ∑ j, ξ_j T_j(x))`, a uniformly most powerful unbiased test of `θ = θ₀`
against `θ ≠ θ₀` at level `a` is the conditional test that, given `T = t`, rejects when
`U < C₁(t)` or `U > C₂(t)`, accepts when `C₁(t) < U < C₂(t)`, and rejects with probability
`γ_i(t)` when `U = C_i(t)`, where the constants are such that, at `θ₀`, `E[φ | T = t] = a` and
`E[U φ | T = t] = a E[U | T = t]`.

- [`External.Lehmann1959.exists_isConditional`](UnbiasedTests.lean): there is such a test.
- [`External.Lehmann1959.theorem3`](UnbiasedTests.lean): every such test is unbiased, and at every
  alternative it is at least as powerful as every unbiased test of level `a`.

**The Lean form.** The sample space is finite, the measure `μ` gives each point a positive mass,
and `(θ, ξ)` ranges over the whole of `ℝ × ℝ^κ`. Theorem 4.4.1 has a general sample space and a
convex parameter space of full dimension. The conditional expectations are sums over the fibers of
`T`, multiplied by the mass of the fiber, and the level satisfies `0 < a < 1`. The one-sided and
the interval hypotheses of the theorem are not included.

**Use.** Holland and Leinhardt cite the theorem on p. 41, for the test of `H₀` against `H₂`
([`Holland1981.isUMPUnbiasedTest_mutuals`](../../ConditionalTests.lean)), and on p. 43, for the
test of `δ = 0` in the family `p₂`
([`Holland1981.isUMPUnbiasedTest_p2`](../../ConditionalTests.lean)). There `μ` is the counting
measure on the adjacency matrices and `θ₀ = 0`.

**Proof.**

- Existence, on each fiber of `T`: a test function that maximizes `E[U² φ | T = t]` under the two
  side conditions exists by compactness. If it were less than 1 at two values of `U` and positive
  at a value between them, moving rejection probability from the middle value to the outer ones
  would keep the side conditions and increase `E[U² φ | T = t]`. This is the generalized
  fundamental lemma of Neyman and Pearson for the function `U²`.
- Necessary conditions: the power of an unbiased test is continuous in `θ`, so it is `a` at `θ₀`
  for every `ξ`. It has a minimum there, so its derivative vanishes. By the completeness of `T`
  (distinct exponential functions of `ξ` are linearly independent) the two identities hold on each
  fiber.
- Optimality: for `θ ≠ θ₀`, the convex function `exp ((θ - θ₀) u)` is above its secant through
  `C₁(t)` and `C₂(t)` (the tangent when they are equal) outside the interval and below it inside.
  The secant contributes nothing to the difference of the powers, by the side conditions. The
  comparison with the constant test `a` shows that the conditional test is unbiased.
