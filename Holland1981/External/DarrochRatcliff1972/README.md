# Darroch and Ratcliff 1972

J. N. Darroch and D. Ratcliff, *Generalized iterative scaling for log-linear models*, Annals of
Mathematical Statistics 43 (1972), 1470-1480, <https://doi.org/10.1214/aoms/1177692379>.

- **Statements**, [`Convergence.lean`](Convergence.lean): `External.DarrochRatcliff1972.theorem1` for
  one set of constraints `∑ i, a_ri p_i = h_r`, and `External.DarrochRatcliff1972.corollary2` for
  several sets, of any finite sizes, whose steps are applied cyclically. The constraints have a positive solution. Then the
  iterates from a positive sub-probability function `π` converge to the unique positive solution of
  the form `p_i = π_i ∏ r, l_r ^ a_ri`.
- **Use in the paper**: Section 3.1 cites the source for the convergence of the algorithm of
  Eqs. (31)-(41). There the constraints are the observed degrees and the observed number of mutual
  pairs, together with the normalization of each dyad. A single digraph need not give them a positive
  solution, for example when a node receives no ties, and some of the denominators of the algorithm
  bound the current values of the constraints instead of being equal to them. The paper's convergence
  theorems therefore rest on the general form in
  [`GeneralizedIterativeScaling.lean`](../../Basic/Analysis/GeneralizedIterativeScaling.lean), whose
  solution is only nonnegative and whose denominators may be larger than the current values.
- **Argument**: the divergence `∑ i, u_i log (u_i / q_i)` of a solution `u` from the iterates `q`
  decreases at each step, by an amount that forces the values of the constraints at the iterates to
  their limits. A cluster point of the iterates is then a solution, its divergence from the iterates
  decreases to zero, and so the iterates converge to it. The multipliers `l` exist because
  `log (p / π)` is orthogonal to every vector that the constraints annihilate, so it is a linear
  combination of the rows of the constraints. Theorem 1 is the case of one set in Corollary 2.
- **Difference from the source's argument**: the source identifies the limit by showing that every
  cluster point is a solution of the form `π_i ∏ r, l_r ^ a_ri`, of which there is only one. Here the
  limit is identified by its divergence from the iterates, which also works when the limit has zeros and
  no such form. The source bounds the decrease of the divergence by a quadratic form; here the bound is
  `∑ i, (√u_i - √v_i)²`.
