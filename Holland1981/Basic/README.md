# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Holland1981/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents |
| --- | --- |
| `Analysis/GeneralizedIterativeScaling` | generalized iterative scaling with several sets of constraints, of any finite sizes, applied in turn: its convergence, when the constraints have a nonnegative solution, to the limit of the log-linear family that satisfies them |
| `Analysis/Sigmoid` | the logistic function `Real.sigmoid` in terms of the odds |
| `LinearAlgebra/RowSpace` | a vector orthogonal to the kernel of a real matrix is a combination of its rows |
| `Probability/ChiSquared` | the chi-squared law: sums of squares of independent standard normal variables, projections of standard Gaussian vectors, the maximum of the squares of standardized linear combinations |
| `Probability/ChiSquaredOne` | bounds for the chi-squared law with one degree of freedom: its median and its tails |
| `Probability/ExponentialFamily` | finite exponential families: the likelihood is maximal where the expected statistics are the observed ones, and conversely; uniqueness of the maximal law |
| `Probability/Independence` | finitely many discrete random variables are independent when the probabilities of their joint values are the products |
