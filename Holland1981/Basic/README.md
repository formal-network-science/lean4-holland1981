# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Holland1981/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib and, for the chi-squared
law, `NetworkScience/ForMathlib/Probability/ChiSquared` of lean4-netsci.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents |
| --- | --- |
| `Analysis/Sigmoid` | the logistic function `Real.sigmoid` in terms of the odds |
| `LinearAlgebra/RowSpace` | a vector orthogonal to the kernel of a real matrix is a combination of its rows |
| `Probability/ChiSquared` | the chi-squared law: projections of standard Gaussian vectors, the maximum of the squares of standardized linear combinations |
| `Probability/ChiSquaredOne` | bounds for the chi-squared law with one degree of freedom: its median and its tails |
| `Probability/Independence` | finitely many discrete random variables are independent when the probabilities of their joint values are the products |

General results that the proofs take from lean4-netsci (`NetworkScience/ForMathlib/`): sums and products
over the dyads of an array (`Algebra/BigOperators/DyadSum`), the convergence of generalized iterative
scaling (`Analysis/GeneralizedIterativeScaling`), the likelihood of finite exponential families
(`Probability/FiniteExponentialFamily`), and the sums of squares of independent standard normal variables
(`Probability/ChiSquared`).
