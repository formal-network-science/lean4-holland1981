module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Holland1981/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Holland1981 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciStatistics
import all Holland1981.Basic.Analysis.Sigmoid
import all Holland1981.Basic.LinearAlgebra.RowSpace
import all Holland1981.Basic.Probability.ChiSquared
import all Holland1981.Basic.Probability.ChiSquaredOne
import all Holland1981.Basic.Probability.Independence
import all Holland1981.Bivariate
import all Holland1981.Bivariate.Artifact
import all Holland1981.ClosedForms
import all Holland1981.ConditionalTests
import all Holland1981.Defs
import all Holland1981.DyadModel
import all Holland1981.Dyads
import all Holland1981.External.DarrochRatcliff1972.Convergence
import all Holland1981.External.Lehmann1959.UnbiasedTests
import all Holland1981.Hypotheses
import all Holland1981.Introduction
import all Holland1981.IterativeScaling
import all Holland1981.IterativeScaling.Cells
import all Holland1981.IterativeScaling.Halves
import all Holland1981.IterativeScaling.Likelihood
import all Holland1981.IterativeScaling.Limits
import all Holland1981.IterativeScaling.Steps
import all Holland1981.IterativeScaling.Ties
import all Holland1981.LikelihoodEquations
import all Holland1981.NullModel
import all Holland1981.P1
import all Holland1981.Sampson
import all Holland1981.Sampson.Boundary
import all Holland1981.Sampson.Certificate
import all Holland1981.Sampson.Fit
import all Holland1981.Sampson.Logarithms
import all Holland1981.Simulation
import all Holland1981.Solution
import all Holland1981.SpecialCases
import all Holland1981.TriadCensus

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.


Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Generalized iterative scaling, Darroch and Ratcliff 1972, Theorem 1",
     ``External.DarrochRatcliff1972.theorem1),
   ("Cyclic iterative scaling, Darroch and Ratcliff 1972, Corollary 2",
     ``External.DarrochRatcliff1972.corollary2),
   ("Iterative scaling for a nonnegative solution",
     ``GeneralizedIterativeScaling.exists_tendsto),
   ("Uniqueness of the limit of iterative scaling",
     ``GeneralizedIterativeScaling.eq_of_tendsto),
   ("The existence of conditional tests, Lehmann 1959, Chapter 4, Theorem 3",
     ``External.Lehmann1959.exists_isConditional),
   ("Uniformly most powerful unbiased tests, Lehmann 1959, Chapter 4, Theorem 3",
     ``External.Lehmann1959.theorem3)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("fig:2:margins", ``Holland1981.figure2_margins),
   ("mutuals-card", ``Holland1981.mutuals_eq_card),
   ("in-degree-card", ``Holland1981.inDegree_eq_card),
   ("eq:3:edges", ``Holland1981.equation3),
   ("mean-out", ``Holland1981.mean_outDegree),
   ("symmetric", ``Holland1981.edges_eq_two_mul_mutuals),
   ("eq:6", ``Holland1981.equation6),
   ("eq:7", ``Holland1981.equation7),
   ("eq:12:sum", ``Holland1981.equation12),
   ("eq:13:law", ``Holland1981.equation13),
   ("dyads-specify", ``Holland1981.hasDyads_iff),
   ("eq:14", ``Holland1981.equation14),
   ("natural-parameters", ``Holland1981.natural_parameters),
   ("eq:17", ``Holland1981.equation17),
   ("force-of-reciprocation", ``Holland1981.rhoOf_pos_iff),
   ("eq:18", ``Holland1981.equation18),
   ("eq:21", ``Holland1981.equation21),
   ("odds-factors", ``Holland1981.exp_thetaOf_eq_mul),
   ("eq:22:solve", ``Holland1981.equation22),
   ("normalizer", ``Holland1981.normalizer_eq),
   ("p1-dyads", ``Holland1981.p1_iff_hasDyads),
   ("more-general", ``Holland1981.exists_not_p1),
   ("constraint", ``Holland1981.exists_mem_H₃),
   ("identifying", ``Holland1981.p1_injOn),
   ("table:1:1", ``Holland1981.table1_uniform),
   ("table:1:2", ``Holland1981.table1_iid),
   ("table:1:3", ``Holland1981.table1_dyads),
   ("table:1:4", ``Holland1981.table1_rows),
   ("table:1:5", ``Holland1981.table1_columns),
   ("table:1:6", ``Holland1981.table1_independent),
   ("table:1:7", ``Holland1981.table1_symmetric),
   ("table:1:7:complete", ``Holland1981.table1_symmetric_complete),
   ("table:1:7:limit", ``Holland1981.table1_symmetric_limit),
   ("table:1:8", ``Holland1981.table1_asymmetric),
   ("density", ``Holland1981.expect_edges_strictMono),
   ("productivity", ``Holland1981.expect_outDegree_rows),
   ("productivity-limits", ``Holland1981.outDegree_rows_limits),
   ("attractiveness", ``Holland1981.expect_inDegree_columns),
   ("attractiveness-limits", ``Holland1981.inDegree_columns_limits),
   ("simulation", ``Holland1981.simulate_law),
   ("fig:3:margins", ``Holland1981.figure3_margins),
   ("fig:3:statistics", ``Holland1981.figure3_statistics),
   ("fig:3:comparisons", ``Holland1981.figure3_comparisons),
   ("fig:3:near", ``Holland1981.figure3_near),
   ("fig:3:mean", ``Holland1981.figure3_expect_meanDegree),
   ("table:2:a", ``Holland1981.table2_expect_meanDegree),
   ("eq:27", ``Holland1981.equation27),
   ("eq:28:mean", ``Holland1981.expect_mutuals),
   ("eq:29:mean", ``Holland1981.expect_outDegree),
   ("eq:30:mean", ``Holland1981.expect_inDegree),
   ("eq:28", ``Holland1981.isMLE_iff),
   ("eq:45", ``Holland1981.isMLE_H₁_iff),
   ("eq:28:H2", ``Holland1981.isMLE_H₂_iff),
   ("eq:28:H0", ``Holland1981.isMLE_H₀_iff),
   ("mle-unique", ``Holland1981.isMLE_unique),
   ("beta-minus-infinity", ``Holland1981.p1_lt_of_inDegree_eq_zero),
   ("beta-minus-infinity:no-mle", ``Holland1981.not_isMLE_of_inDegree_eq_zero),
   ("scaling:start", ``Holland1981.tables_zero),
   ("scaling", ``Holland1981.cycle_tendsto),
   ("scaling:zeros", ``Holland1981.cycle_eq_zero_of_inDegree),
   ("scaling:zeros:fit", ``Holland1981.IsFit.eq_zero_of_inDegree),
   ("scaling:H1", ``Holland1981.cycle_H₁_tendsto),
   ("scaling:H2", ``Holland1981.cycle_H₂_tendsto),
   ("eq:43", ``Holland1981.tiesOf_q),
   ("eq:44", ``Holland1981.equation44),
   ("eq:44:indep", ``Holland1981.p1_eq_prod_of_rho_eq_zero),
   ("scaling:ties:start", ``Holland1981.tiesOf_tables_zero),
   ("scaling:ties", ``Holland1981.tieCycle_tendsto),
   ("eq:54:limits", ``Holland1981.IsFit.tie_H₀),
   ("scaling:ties:three-way", ``Holland1981.tieCycle_eq_proportionalFitting),
   ("eq:54", ``Holland1981.equation54),
   ("eq:54:exists", ``Holland1981.exists_isMLE_H₀_iff),
   ("eq:54:tables", ``Holland1981.tables_of_isMLE_H₀),
   ("eq:54:columns", ``Holland1981.isMLE_columns_iff),
   ("eq:54:columns-equal", ``Holland1981.beta_eq_of_inDegree_eq),
   ("eq:65:null", ``Holland1981.mutuals_add_asymmetrics_add_nulls),
   ("eq:65", ``Holland1981.equation65),
   ("eq:66", ``Holland1981.equation66),
   ("hypotheses:nested", ``Holland1981.hypotheses_nested),
   ("eq:26:dimension", ``Holland1981.finrank_H₃),
   ("hypotheses:nuisance", ``Holland1981.finrank_H₁),
   ("hypotheses:H2-H3", ``Holland1981.finrank_H₂),
   ("eq:59", ``Holland1981.equation59),
   ("table:2:chi-squared", ``Holland1981.chiSquared_one),
   ("table:2:averages", ``Holland1981.table2_averages),
   ("table:2:bias", ``Holland1981.table2_bias),
   ("table:2:trend", ``Holland1981.table2_trend),
   ("table:2:A-B", ``Holland1981.table2_A_B),
   ("umpu:reciprocity", ``Holland1981.isUMPUnbiasedTest_mutuals),
   ("null-conditional", ``Holland1981.p1_eq_of_outDegree_eq),
   ("p1-conditional", ``Holland1981.p1_eq_of_statistics_eq),
   ("eq:61:p1", ``Holland1981.p2_zero),
   ("eq:61:linear", ``Holland1981.range_p2_eq),
   ("umpu:fit", ``Holland1981.isUMPUnbiasedTest_p2),
   ("eq:62", ``Holland1981.equation62),
   ("fig:4:classes", ``Holland1981.existsUnique_isomorphic_triad),
   ("fig:4:codes", ``Holland1981.triad_code),
   ("triad-census:sum", ``Holland1981.sum_triadCensus),
   ("intransitivity", ``Holland1981.sum_intransitivityWeights_mul),
   ("eq:64:max", ``Holland1981.exists_tau_sq_eq_tauSqMax),
   ("eq:64:chi-squared", ``Holland1981.map_tauSqMax_multivariateGaussian),
   ("eq:63:moments", ``Holland1981.weighted_census_moments),
   ("eq:64:df", ``Holland1981.rank_censusCovariance_le),
   ("eq:64:df-attained", ``Holland1981.exists_rank_censusCovariance_eq),
   ("fig:5:margins", ``Holland1981.sampson_margins),
   ("table:3", ``Holland1981.table3),
   ("table:3:ratios", ``Holland1981.table3_ratios),
   ("table:7:exists", ``Holland1981.exists_isSampsonFit),
   ("table:7:values", ``Holland1981.table7),
   ("table:7:odds-ratio", ``Holland1981.exp_table7),
   ("table:7:odds-ratio-exact", ``Holland1981.odds_ratio_sampson),
   ("table:7:beta-monotone", ``Holland1981.table7_beta_monotone),
   ("table:7:rho-zero", ``Holland1981.table7_rho_zero),
   ("table:7:rho-alpha-zero", ``Holland1981.table7_rho_alpha_zero),
   ("table:7:alpha-monotone", ``Holland1981.table7_alpha_not_monotone),
   ("table:4:values", ``Holland1981.table4_values),
   ("table:4:margins", ``Holland1981.table4_margins),
   ("table:5:values", ``Holland1981.table5_eq),
   ("table:6", ``Holland1981.table6),
   ("fig:6:codes", ``Holland1981.figure6_codes),
   ("fig:6:most", ``Holland1981.most_ties_unexpected),
   ("table:5:unexpected", ``Holland1981.table5_unexpected),
   ("fig:5:block-ties", ``Holland1981.sampson_block_ties),
   ("table:5:blocks", ``Holland1981.unexpectedTies_blocks),
   ("table:5:exact", ``Holland1981.residuals_sampson),
   ("eq:66:sampson", ``Holland1981.equation66_sampson),
   ("llr:sampson", ``Holland1981.llr_sampson),
   ("llr:sampson:significance", ``Holland1981.chiSquared_one_llr),
   ("table:3:intran", ``Holland1981.table3_intran),
   ("table:8:census", ``Holland1981.triadCensus_sampson),
   ("table:8:differences", ``Holland1981.table8_differences),
   ("table:8:tau", ``Holland1981.table8_tau),
   ("eq:67", ``Holland1981.equation67),
   ("artifact", ``Holland1981.expectEntryCovariance_pos),
   ("artifact:wide", ``Holland1981.eventually_expectEntryCovariance_pos),
   ("eq:71", ``Holland1981.equation71),
   ("eq:72", ``Holland1981.equation72),
   ("mutually-exclusive", ``Holland1981.prob_eq_zero_of_mutuallyExclusive),
   ("eq:73", ``Holland1981.equation73),
   ("eq:79", ``Holland1981.equation79),
   ("eq:79:dyads", ``Holland1981.bivariateP1_of_dyads),
   ("eq:79:exists", ``Holland1981.exists_isRestrictedBy),
   ("eq:79:independent", ``Holland1981.bivariateP1_eq_mul)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Holland1981/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Holland1981Challenge.equation6_7,
   ``Holland1981Challenge.p1_iff_hasDyads,
   ``Holland1981Challenge.restrictions_iff,
   ``Holland1981Challenge.p1_identifiable,
   ``Holland1981Challenge.likelihood_equations,
   ``Holland1981Challenge.iterative_scaling,
   ``Holland1981Challenge.iterative_scaling_ties,
   ``Holland1981Challenge.equation54,
   ``Holland1981Challenge.equation66,
   ``Holland1981Challenge.umpu_reciprocity,
   ``Holland1981Challenge.umpu_goodness_of_fit,
   ``Holland1981Challenge.sixteen_triads,
   ``Holland1981Challenge.tau_sq_max_chiSquared,
   ``Holland1981Challenge.llr_sampson,
   ``Holland1981Challenge.equation79,
   ``Holland1981Challenge.bivariateP1_eq_mul]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Holland1981` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or a module of a library this
repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Holland1981).isPrefixOf m && m != `Holland1981.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciStatistics).isPrefixOf m

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
