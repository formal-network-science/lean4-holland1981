module

public import Holland1981.ClosedForms
public import Holland1981.Hypotheses
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Holland1981.Basic.Probability.ChiSquared

/-! # Section 3.3: the triad census

The sixteen isomorphism classes of triads of Figure 4, the triad census of a digraph, and the test
statistics `τ(w)` and `τ²(max)` of Eqs. (63) and (64). -/

@[expose] public section

namespace Holland1981

open Finset Matrix MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-- Two digraphs on the same nodes are isomorphic. -/
def Isomorphic (x y : AdjMatrix g) : Prop :=
  ∃ σ : Equiv.Perm (Fin g), ∀ i j, y.1 (σ i) (σ j) = x.1 i j

/-- The digraph with the edges in the list `E`. -/
def ofEdges (E : List (Fin g × Fin g)) : AdjMatrix g :=
  ⟨fun i j ↦ decide (i ≠ j ∧ (i, j) ∈ E), fun i ↦ by simp⟩

/-- The sixteen triads of **Figure 4** (`holland1981:fig:4`), p. 43, in its order: 003, 012, 102,
021D, 021U, 021C, 111D, 111U, 030T, 030C, 201, 120D, 120U, 120C, 210 and 300. The nodes 0, 1 and 2
are those at the bottom left, at the top and at the bottom right. -/
def triad : Fin 16 → AdjMatrix 3 :=
  ![ofEdges [], ofEdges [(0, 1)], ofEdges [(0, 1), (1, 0)], ofEdges [(1, 0), (1, 2)],
    ofEdges [(0, 1), (2, 1)], ofEdges [(0, 1), (1, 2)], ofEdges [(1, 2), (0, 2), (2, 0)],
    ofEdges [(2, 1), (0, 2), (2, 0)], ofEdges [(0, 1), (2, 1), (0, 2)],
    ofEdges [(1, 0), (2, 1), (0, 2)], ofEdges [(0, 1), (1, 0), (0, 2), (2, 0)],
    ofEdges [(1, 0), (1, 2), (0, 2), (2, 0)], ofEdges [(0, 1), (2, 1), (0, 2), (2, 0)],
    ofEdges [(0, 1), (1, 2), (0, 2), (2, 0)], ofEdges [(0, 1), (1, 2), (2, 1), (0, 2), (2, 0)],
    ofEdges [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]]

/-- The number in `Fin 16` of the triad type of a digraph on the nodes 0, 1 and 2, from its entries
`x₀₁`, `x₁₀`, `x₁₂`, `x₂₁`, `x₀₂` and `x₂₀`. The entries are the binary digits of a number `n < 64`,
from the lowest to the highest, and the type is the coefficient of `16 ^ n` in a constant. -/
def triadType (a b c d e f : Bool) : Fin 16 :=
  ⟨0xfeeaedc7ebd6a672ecd7b883d8956451edb6d985c8847531a762654173512110 /
    16 ^ (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat) % 16,
    Nat.mod_lt _ (by norm_num)⟩

/-- The digraph on three nodes with the entries `x₀₁`, `x₁₀`, `x₁₂`, `x₂₁`, `x₀₂` and `x₂₀`. -/
private def ofSix (a b c d e f : Bool) : AdjMatrix 3 :=
  ⟨![![false, a, e], ![b, false, c], ![f, d, false]], by decide +revert⟩

/-- A digraph on three nodes is given by its six entries. -/
private lemma eq_ofSix (y : AdjMatrix 3) :
    y = ofSix (y.1 0 1) (y.1 1 0) (y.1 1 2) (y.1 2 1) (y.1 0 2) (y.1 2 0) := by
  ext i j
  have h := y.2
  fin_cases i <;> fin_cases j <;> simp [ofSix, h]

/-- The number of the triad type of a digraph on three nodes. -/
private def typeOf (y : AdjMatrix 3) : Fin 16 :=
  triadType (y.1 0 1) (y.1 1 0) (y.1 1 2) (y.1 2 1) (y.1 0 2) (y.1 2 0)

/-- A digraph on three nodes is isomorphic to the triad of its type. -/
private lemma isomorphic_triad_typeOf (y : AdjMatrix 3) : Isomorphic (triad (typeOf y)) y := by
  rw [eq_ofSix y]
  generalize y.1 0 1 = a, y.1 1 0 = b, y.1 1 2 = c, y.1 2 1 = d, y.1 0 2 = e, y.1 2 0 = f
  unfold Isomorphic
  revert a b c d e f
  decide +kernel

/-- The type of a digraph on three nodes is invariant under isomorphism. -/
private lemma typeOf_eq_of_isomorphic {k : Fin 16} {y : AdjMatrix 3} (h : Isomorphic (triad k) y) :
    typeOf y = k := by
  obtain ⟨σ, hσ⟩ := h
  have h1 : ∀ i j, y.1 i j = (triad k).1 (σ.symm i) (σ.symm j) := fun i j ↦ by simp [← hσ]
  simp only [typeOf, h1]
  generalize σ.symm = τ
  clear h1 hσ
  revert k τ
  decide +kernel

/-- **p. 43** (`holland1981:fig:4:classes`): there are 16 nonisomorphic triads of a digraph, those
of Figure 4. -/
theorem existsUnique_isomorphic_triad (y : AdjMatrix 3) : ∃! k, Isomorphic (triad k) y :=
  ⟨typeOf y, isomorphic_triad_typeOf y, fun _ h ↦ (typeOf_eq_of_isomorphic h).symm⟩

/-- **Figure 4, the codes** (`holland1981:fig:4:codes`), p. 43: the digits of the code of a triad
are the numbers of its mutual, asymmetric and null pairs. -/
theorem triad_code (k : Fin 16) : (mutuals (triad k), asymmetrics (triad k), nulls (triad k)) =
    ![(0, 0, 3), (0, 1, 2), (1, 0, 2), (0, 2, 1), (0, 2, 1), (0, 2, 1), (1, 1, 1), (1, 1, 1),
      (0, 3, 0), (0, 3, 0), (2, 0, 1), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 1, 0), (3, 0, 0)]
        k := by
  revert k
  decide +kernel

/-- The nodes of `s` form a triad of `x` of the type `k`. -/
def IsTriadOn (x : AdjMatrix g) (s : Finset (Fin g)) (k : Fin 16) : Prop :=
  ∃ f : Fin 3 ↪ Fin g, univ.map f = s ∧ ∀ i j, x.1 (f i) (f j) = (triad k).1 i j

open Classical in
/-- `T`, the triad census of `x` (`holland1981:triad-census`), p. 43: its entry `k` is the number of
triples of nodes of `x` of the triad type `k`. -/
noncomputable def triadCensus (x : AdjMatrix g) (k : Fin 16) : ℕ :=
  #{s : Finset (Fin g) | IsTriadOn x s k}

/-- The digraph that `x` induces on the nodes `f 0`, `f 1` and `f 2`. -/
private def induced (x : AdjMatrix g) (f : Fin 3 → Fin g) : AdjMatrix 3 :=
  ⟨fun i j ↦ x.1 (f i) (f j), fun i ↦ x.2 (f i)⟩

/-- The type of the triad on three nodes can be computed from any order of the nodes. -/
private lemma isTriadOn_map_iff (x : AdjMatrix g) (f : Fin 3 ↪ Fin g) (k : Fin 16) :
    IsTriadOn x (univ.map f) k ↔ typeOf (induced x f) = k := by
  constructor
  · rintro ⟨f', hf', h⟩
    refine typeOf_eq_of_isomorphic ?_
    have h1 (i) : ∃ j, f j = f' i := by
      have := (Finset.ext_iff.1 hf' (f' i)).1 (by simp)
      simpa using this
    choose σ hσ using h1
    have hinj : Function.Injective σ := fun i j hij ↦ f'.injective (by rw [← hσ, ← hσ, hij])
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun i j ↦ by
      simp [induced, hσ, h]⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := isomorphic_triad_typeOf (induced x f)
    refine ⟨σ.toEmbedding.trans f, ?_, fun i j ↦ by simpa [induced] using hσ i j⟩
    rw [← Finset.map_map, map_univ_equiv]

/-- The three nodes `i < j < l`, as an embedding. -/
private def embed {i j l : Fin g} (hij : i < j) (hjl : j < l) : Fin 3 ↪ Fin g :=
  ⟨![i, j, l], by
    intro a b h
    have := hij.trans hjl
    fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt, ne_of_gt]⟩

private lemma map_embed {i j l : Fin g} (hij : i < j) (hjl : j < l) :
    univ.map (embed hij hjl) = {i, j, l} := by
  ext a
  have h (b) : embed hij hjl b = ![i, j, l] b := rfl
  simp [h, Fin.exists_fin_succ, eq_comm]

/-- The triad census, computed: `T_k` is the number of the triples of nodes `i < j < l` whose six
entries give the type `k`. -/
theorem triadCensus_eq_card (x : AdjMatrix g) (k : Fin 16) :
    triadCensus x k = #{e : Fin g × Fin g × Fin g | e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧
      triadType (x.1 e.1 e.2.1) (x.1 e.2.1 e.1) (x.1 e.2.1 e.2.2) (x.1 e.2.2 e.2.1)
        (x.1 e.1 e.2.2) (x.1 e.2.2 e.1) = k} := by
  classical
  symm
  refine card_bij (fun e _ ↦ {e.1, e.2.1, e.2.2}) ?_ ?_ ?_
  · rintro ⟨i, j, l⟩ h
    simp only [mem_filter_univ] at h ⊢
    obtain ⟨hij, hjl, h⟩ := h
    rw [← map_embed hij hjl, isTriadOn_map_iff]
    exact h
  · rintro ⟨i, j, l⟩ h ⟨i', j', l'⟩ h' heq
    simp only [mem_filter_univ] at h h'
    have h1 (a) := Finset.ext_iff.1 heq a
    simp only [mem_insert, mem_singleton] at h1
    have := h1 i; have := h1 j; have := h1 l; have := h1 i'; have := h1 j'; have := h1 l'
    clear h1 heq
    simp only [Prod.mk.injEq]
    omega
  · intro s hs
    rw [mem_filter_univ] at hs
    obtain ⟨f, rfl, h⟩ := hs
    have hc : #(univ.map f) = 3 := by simp
    let f' := (univ.map f).orderEmbOfFin hc
    have hs : univ.map f'.toEmbedding = univ.map f := by
      ext a
      simp [f']
    have h01 : f' 0 < f' 1 := f'.strictMono (by decide)
    have h12 : f' 1 < f' 2 := f'.strictMono (by decide)
    refine ⟨(f' 0, f' 1, f' 2), ?_, ?_⟩
    · simp only [mem_filter_univ]
      refine ⟨h01, h12, ?_⟩
      exact (isTriadOn_map_iff x f'.toEmbedding k).1 (hs ▸ ⟨f, rfl, h⟩)
    · rw [← hs, ← map_embed h01 h12]
      congr 1
      ext a
      fin_cases a <;> rfl

/-- The triad census, computed as a sum over the nodes `i < j < l`. The sum can be evaluated in the
kernel, by `decide +kernel`. -/
theorem triadCensus_eq_sum (x : AdjMatrix g) (k : Fin 16) :
    triadCensus x k = ∑ i, ∑ j with i < j, ∑ l with j < l,
      if triadType (x.1 i j) (x.1 j i) (x.1 j l) (x.1 l j) (x.1 i l) (x.1 l i) = k then 1
        else 0 := by
  simp only [triadCensus_eq_card, card_filter, Fintype.sum_prod_type, sum_filter, ite_and]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Three nodes form a triad of exactly one type. -/
private lemma existsUnique_isTriadOn (x : AdjMatrix g) {s : Finset (Fin g)} (hs : #s = 3) :
    ∃! k, IsTriadOn x s k := by
  have h : s = univ.map (s.orderEmbOfFin hs).toEmbedding := by
    ext a
    simp
  rw [h]
  simp only [isTriadOn_map_iff]
  exact existsUnique_eq'

/-- **p. 43** (`holland1981:triad-census:sum`): each of the `(g choose 3)` triples of nodes defines
one triad. -/
theorem sum_triadCensus (x : AdjMatrix g) : ∑ k, triadCensus x k = g.choose 3 := by
  classical
  have h (s : Finset (Fin g)) :
      (∑ k, if IsTriadOn x s k then 1 else 0) = if #s = 3 then 1 else 0 := by
    split_ifs with hs
    · obtain ⟨k, hk, huniq⟩ := existsUnique_isTriadOn x hs
      rw [Fintype.sum_eq_single k fun l hl ↦ ite_eq_right fun h ↦ hl (huniq l h), ite_eq_left hk]
    · refine sum_eq_zero fun k _ ↦ ite_eq_right ?_
      rintro ⟨f, rfl, -⟩
      exact hs (by simp)
  simp only [triadCensus, card_filter]
  rw [sum_comm]
  simp only [h]
  rw [← card_filter, univ_filter_card_eq, card_powersetCard, card_univ, Fintype.card_fin]

/-- A weighted sum of the triad census is the sum of the weights of the types of the triples
`i < j < l`. -/
theorem sum_mul_triadCensus (x : AdjMatrix g) (w : Fin 16 → ℕ) :
    ∑ k, w k * triadCensus x k = ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then
      w (triadType (x.1 i j) (x.1 j i) (x.1 j l) (x.1 l j) (x.1 i l) (x.1 l i)) else 0 := by
  simp only [triadCensus_eq_card, card_filter, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases h : i < j ∧ j < l
  · simp [h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by tauto), mul_zero]

/-- A sum over the ordered triples of distinct nodes, as a sum over the triples `i < j < l` of the
six terms of the triple. -/
private lemma sum_distinct_eq (F : Fin g → Fin g → Fin g → ℕ) :
    (∑ i, ∑ j, ∑ l, if i ≠ j ∧ j ≠ l ∧ i ≠ l then F i j l else 0) =
      ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then
        F i j l + F i l j + F j i l + F l i j + F j l i + F l j i else 0 := by
  let S (G : Fin g → Fin g → Fin g → ℕ) : ℕ := ∑ i, ∑ j, ∑ l, G i j l
  have h12 (G) : S G = S fun i j l ↦ G j i l := sum_comm
  have h23 (G) : S G = S fun i j l ↦ G i l j := sum_congr rfl fun i _ ↦ sum_comm
  let T (i j l : Fin g) (n : ℕ) : ℕ := if i < j ∧ j < l then n else 0
  have h1 : S (fun i j l ↦ if i ≠ j ∧ j ≠ l ∧ i ≠ l then F i j l else 0) =
      S (fun i j l ↦ T i j l (F i j l)) + S (fun i j l ↦ T i l j (F i j l)) +
      S (fun i j l ↦ T j i l (F i j l)) + S (fun i j l ↦ T j l i (F i j l)) +
      S (fun i j l ↦ T l i j (F i j l)) + S (fun i j l ↦ T l j i (F i j l)) := by
    simp only [S, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [T]
    split_ifs <;> omega
  have h2 : S (fun i j l ↦ if i < j ∧ j < l then
        F i j l + F i l j + F j i l + F l i j + F j l i + F l j i else 0) =
      S (fun i j l ↦ T i j l (F i j l)) + S (fun i j l ↦ T i j l (F i l j)) +
      S (fun i j l ↦ T i j l (F j i l)) + S (fun i j l ↦ T i j l (F l i j)) +
      S (fun i j l ↦ T i j l (F j l i)) + S (fun i j l ↦ T i j l (F l j i)) := by
    simp only [S, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [T]
    split_ifs <;> simp
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [h23 fun i j l ↦ T i l j (F i j l), h12 fun i j l ↦ T j i l (F i j l),
    h12 fun i j l ↦ T j l i (F i j l), h23 fun i j l ↦ T i l j (F j i l),
    h23 fun i j l ↦ T l i j (F i j l), h12 fun i j l ↦ T j i l (F i l j),
    h12 fun i j l ↦ T l j i (F i j l), h23 fun i j l ↦ T l i j (F j i l),
    h12 fun i j l ↦ T j i l (F l i j)]

/-- A sum over the ordered triples of distinct nodes of a function of the six entries of the triple
is the weighted sum of the triad census whose weights are the sums over the six orders of the nodes
of a triad. -/
theorem sum_distinct_eq_sum_mul_triadCensus (x : AdjMatrix g)
    (ψ : Bool → Bool → Bool → Bool → Bool → Bool → ℕ) (w : Fin 16 → ℕ)
    (h : ∀ a b c d e f, ψ a b c d e f + ψ e f d c a b + ψ b a e f c d + ψ f e a b d c +
      ψ c d f e b a + ψ d c b a f e = w (triadType a b c d e f)) :
    (∑ i, ∑ j, ∑ l, if i ≠ j ∧ j ≠ l ∧ i ≠ l then
        ψ (x.1 i j) (x.1 j i) (x.1 j l) (x.1 l j) (x.1 i l) (x.1 l i) else 0) =
      ∑ k, w k * triadCensus x k := by
  rw [sum_distinct_eq, sum_mul_triadCensus]
  simp only [h]

/-- The number of intransitivities of `x` (p. 44): the triples of distinct nodes `i`, `j`, `k` with
`X_ij = 1` and `X_jk = 1` but `X_ik = 0`. -/
def intransitivities (x : AdjMatrix g) : ℕ :=
  #{e : Fin g × Fin g × Fin g | e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1 ≠ e.2.2 ∧ x.1 e.1 e.2.1 = true ∧
    x.1 e.2.1 e.2.2 = true ∧ x.1 e.1 e.2.2 = false}

/-- The weighting vector of the number of intransitivities. -/
def intransitivityWeights : Fin 16 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 1, 0, 3, 2, 0, 0, 2, 1, 0]

/-- **p. 44** (`holland1981:intransitivity`): a weighting vector `w` for which `w'T` is the number
of intransitivities of `x`. -/
theorem sum_intransitivityWeights_mul (x : AdjMatrix g) :
    ∑ k, intransitivityWeights k * triadCensus x k = intransitivities x := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun a _ c _ e _ ↦ (a && c && !e).toNat) _
    (by decide), intransitivities, card_filter]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  cases x.1 i j <;> cases x.1 j l <;> cases x.1 i l <;> simp

/-! ### The test statistics -/

section Statistics

variable {ι : Type*} [Fintype ι]

/-- `τ(w) = (w'T - w'μ) / √(w'Σw)`, **Eq. (63)** (`holland1981:eq:63`), p. 44. -/
noncomputable def tau (μ : ι → ℝ) (S : Matrix ι ι ℝ) (T w : ι → ℝ) : ℝ :=
  (w ⬝ᵥ T - w ⬝ᵥ μ) / √(w ⬝ᵥ S *ᵥ w)

/-- `τ²(max)`, the maximum of `τ²(w)` over `w`, **Eq. (64)** (`holland1981:eq:64`), p. 44. -/
noncomputable def tauSqMax (μ : ι → ℝ) (S : Matrix ι ι ℝ) (T : ι → ℝ) : ℝ :=
  ⨆ w, tau μ S T w ^ 2

/-- `τ²(w)` at `T = μ + Σ v` is `(w'Σv)² / (w'Σw)`. -/
private lemma tau_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ v w : ι → ℝ) :
    tau μ S (μ + S *ᵥ v) w ^ 2 = (w ⬝ᵥ S *ᵥ v) ^ 2 / (w ⬝ᵥ S *ᵥ w) := by
  have h : 0 ≤ w ⬝ᵥ S *ᵥ w := by simpa using hS.dotProduct_mulVec_nonneg w
  rw [tau, dotProduct_add, add_sub_cancel_left, div_pow, Real.sq_sqrt h]

/-- The Cauchy–Schwarz inequality for the semidefinite form of `S`. -/
private lemma sq_dotProduct_mulVec_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v w : ι → ℝ) :
    (w ⬝ᵥ S *ᵥ v) ^ 2 ≤ (w ⬝ᵥ S *ᵥ w) * (v ⬝ᵥ S *ᵥ v) := by
  have hnn (u : ι → ℝ) : 0 ≤ u ⬝ᵥ S *ᵥ u := by simpa using hS.dotProduct_mulVec_nonneg u
  have hsymm : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
    have hT : Sᵀ = S := by simpa using hS.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have h (t : ℝ) : 0 ≤ (w ⬝ᵥ S *ᵥ w) * (t * t) + 2 * (w ⬝ᵥ S *ᵥ v) * t + v ⬝ᵥ S *ᵥ v := by
    have := hnn (t • w + v)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- **Eq. (64)** (`holland1981:eq:64:max`), p. 44: the maximum is attained, when `T - μ` is in the
range of the covariance matrix `Σ`, as it is almost surely. -/
theorem exists_tau_sq_eq_tauSqMax {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ v : ι → ℝ) :
    ∃ w, tau μ S (μ + S *ᵥ v) w ^ 2 = tauSqMax μ S (μ + S *ᵥ v) ∧
      ∀ w', tau μ S (μ + S *ᵥ v) w' ^ 2 ≤ tau μ S (μ + S *ᵥ v) w ^ 2 := by
  have hmax : ∀ w', tau μ S (μ + S *ᵥ v) w' ^ 2 ≤ tau μ S (μ + S *ᵥ v) v ^ 2 := by
    intro w
    have hv : 0 ≤ v ⬝ᵥ S *ᵥ v := by simpa using hS.dotProduct_mulVec_nonneg v
    have hw : 0 ≤ w ⬝ᵥ S *ᵥ w := by simpa using hS.dotProduct_mulVec_nonneg w
    rw [tau_sq hS, tau_sq hS, sq (v ⬝ᵥ S *ᵥ v), mul_self_div_self]
    exact div_le_of_le_mul₀ hw hv ((sq_dotProduct_mulVec_le hS v w).trans_eq (mul_comm _ _))
  exact ⟨v, le_antisymm (le_ciSup (f := fun w ↦ tau μ S (μ + S *ᵥ v) w ^ 2)
    ⟨_, Set.forall_mem_range.2 hmax⟩ v) (ciSup_le hmax), hmax⟩

/-- **p. 44** (`holland1981:eq:64:chi-squared`): if `T` is normal with mean `μ` and covariance
matrix `Σ`, the distribution of `τ²(max)` is chi-squared. Its number of degrees of freedom is the
rank of `Σ`. -/
theorem map_tauSqMax_multivariateGaussian [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hr : 0 < S.rank) (μ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (fun T : EuclideanSpace ℝ ι ↦ tauSqMax μ S T) =
      chiSquared S.rank :=
  multivariateGaussian_map_iSup_sq_div hS hr μ

end Statistics

/-! ### The degrees of freedom -/

/-- `COR(out, in)`, the correlation of the out-degree and the in-degree of a node (p. 44). -/
noncomputable def corOutIn (x : AdjMatrix g) : ℝ :=
  (∑ i, ((outDegree x i : ℝ) - meanDegree x) * (inDegree x i - meanDegree x)) / g /
    √(varOut x * varIn x)

open Classical in
/-- The adjacency matrices with the values of `M`, `X̄`, `V(in)`, `V(out)` and `COR(out, in)` that
`x` has. -/
noncomputable def sameSummary (x : AdjMatrix g) : Finset (AdjMatrix g) :=
  {y | mutuals y = mutuals x ∧ meanDegree y = meanDegree x ∧ varIn y = varIn x ∧
    varOut y = varOut x ∧ corOutIn y = corOutIn x}

/-- `μ`, the conditional mean of the triad census given the five summary statistics of `x`, when the
adjacency matrices are equally likely. -/
noncomputable def censusMean (x : AdjMatrix g) (k : Fin 16) : ℝ :=
  (∑ y ∈ sameSummary x, (triadCensus y k : ℝ)) / #(sameSummary x)

/-- `Σ`, the conditional covariance matrix of the triad census given the five summary statistics of
`x`. -/
noncomputable def censusCovariance (x : AdjMatrix g) : Matrix (Fin 16) (Fin 16) ℝ :=
  .of fun k l ↦ (∑ y ∈ sameSummary x, ((triadCensus y k : ℝ) - censusMean x k) *
    (triadCensus y l - censusMean x l)) / #(sameSummary x)

/-- **Eq. (63), the moments** (`holland1981:eq:63:moments`), p. 44: the quantities `w'μ` and `w'Σw`
in `τ(w)` are the conditional mean and variance of `w'T`. -/
theorem weighted_census_moments (x : AdjMatrix g) (w : Fin 16 → ℝ) :
    w ⬝ᵥ censusMean x =
        (∑ y ∈ sameSummary x, w ⬝ᵥ fun k ↦ (triadCensus y k : ℝ)) / #(sameSummary x) ∧
      w ⬝ᵥ censusCovariance x *ᵥ w =
        (∑ y ∈ sameSummary x, (w ⬝ᵥ (fun k ↦ (triadCensus y k : ℝ)) - w ⬝ᵥ censusMean x) ^ 2) /
          #(sameSummary x) := by
  constructor
  · simp only [dotProduct, censusMean, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
  · have h (y : AdjMatrix g) : w ⬝ᵥ (fun k ↦ (triadCensus y k : ℝ)) - w ⬝ᵥ censusMean x =
        ∑ k, w k * (triadCensus y k - censusMean x k) := by
      simp only [dotProduct, mul_sub, sum_sub_distrib]
    simp only [h, sq, sum_mul_sum]
    simp only [dotProduct, mulVec, censusCovariance, of_apply, mul_sum, sum_div, sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun _ ↦ sameSummary x) (by simp)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun l _ ↦ by ring

/-! ### Linear functions of the triad census -/

/-- There are `g - 2` nodes other than two given nodes. -/
private lemma sum_ite_distinct {i j : Fin g} (hij : i ≠ j) (n : ℕ) :
    (∑ l, if i ≠ j ∧ j ≠ l ∧ i ≠ l then n else 0) = (g - 2) * n := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  have h : ({l | i ≠ j ∧ j ≠ l ∧ i ≠ l} : Finset (Fin g)) = ({i, j} : Finset (Fin g))ᶜ := by
    ext l
    simp only [mem_filter_univ, mem_compl, mem_insert, mem_singleton]
    tauto
  rw [h, card_compl, card_pair hij, Fintype.card_fin]

private lemma entry_self (x : AdjMatrix g) (i : Fin g) : entry x i i = 0 := by
  simp [entry, x.2 i]

/-- The sum of `X_ij X_ji` over the ordered pairs of nodes counts each mutual pair twice. -/
private lemma sum_mutual (x : AdjMatrix g) :
    ∑ i, ∑ j, entry x i j * entry x j i = 2 * mutuals x := by
  have h := sum_ne_eq_sum_lt fun i j ↦ entry x i j * entry x j i
  have h' (i j) : entry x i j * entry x j i + entry x j i * entry x i j =
    2 * (entry x i j * entry x j i) := by ring
  simp only [h', ← mul_sum] at h
  rw [mutuals, ← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rfl
  · rw [not_not.1 hj, entry_self, zero_mul]

/-- The weighting vector of the number of mutual pairs. -/
private def mutualWeights : Fin 16 → ℕ := ![0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 4, 2, 2, 2, 4, 6]

/-- The weighting vector of the number of edges. -/
private def edgeWeights : Fin 16 → ℕ := ![0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6]

/-- The weighting vector of the number of pairs of edges with the same end. -/
private def inWeights : Fin 16 → ℕ := ![0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 4, 2, 2, 4, 6]

/-- The weighting vector of the number of pairs of edges with the same start. -/
private def outWeights : Fin 16 → ℕ := ![0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 4, 2, 4, 6]

/-- The weighting vector of the number of directed paths of two edges. -/
private def pathWeights : Fin 16 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 2, 2, 2, 3, 4, 6]

/-- `(g - 2) 2 M` is a linear function of the triad census. -/
private lemma sum_mutualWeights (x : AdjMatrix g) :
    ∑ k, mutualWeights k * triadCensus x k = (g - 2) * (2 * mutuals x) := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun a b _ _ _ _ ↦ a.toNat * b.toNat) _
    (by decide), ← sum_mutual, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij, entry_self]
  · exact sum_ite_distinct hij _

/-- `(g - 2) X_{++}` is a linear function of the triad census. -/
private lemma sum_edgeWeights (x : AdjMatrix g) :
    ∑ k, edgeWeights k * triadCensus x k = (g - 2) * edges x := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun a _ _ _ _ _ ↦ a.toNat) _
    (by decide), edges, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij, entry_self]
  · exact sum_ite_distinct hij _

/-- `∑_j X_{+j}² - X_{++}` is a linear function of the triad census. -/
private lemma sum_inWeights (x : AdjMatrix g) :
    ∑ k, inWeights k * triadCensus x k + edges x = ∑ j, inDegree x j ^ 2 := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun a _ _ d _ _ ↦ a.toNat * d.toNat) _
    (by decide), edges, ← sum_add_distrib]
  simp only [inDegree, sq, sum_mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin g)))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← Fintype.sum_ite_eq i fun _ ↦ entry x i j, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [entry_self]
  rcases eq_or_ne j l with rfl | hjl
  · simp [entry_self, hij]
  rcases eq_or_ne i l with rfl | hil
  · simp only [entry, ne_eq, not_true_eq_false, and_false, ite_false, ite_true, zero_add]
    cases x.1 i j <;> rfl
  · simp [hij, hjl, hil, entry]

/-- `∑_i X_{i+}² - X_{++}` is a linear function of the triad census. -/
private lemma sum_outWeights (x : AdjMatrix g) :
    ∑ k, outWeights k * triadCensus x k + edges x = ∑ i, outDegree x i ^ 2 := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun _ b c _ _ _ ↦ b.toNat * c.toNat) _
    (by decide), edges, sum_comm (f := fun i j ↦ entry x i j), ← sum_add_distrib]
  simp only [outDegree, sq, sum_mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin g)))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← Fintype.sum_ite_eq i fun _ ↦ entry x j i, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [entry_self]
  rcases eq_or_ne j l with rfl | hjl
  · simp [entry_self, hij]
  rcases eq_or_ne i l with rfl | hil
  · simp only [entry, ne_eq, not_true_eq_false, and_false, ite_false, ite_true, zero_add]
    cases x.1 j i <;> rfl
  · simp [hij, hjl, hil, entry]

/-- `∑_i X_{i+} X_{+i} - 2 M` is a linear function of the triad census. -/
private lemma sum_pathWeights (x : AdjMatrix g) :
    ∑ k, pathWeights k * triadCensus x k + 2 * mutuals x = ∑ j, outDegree x j * inDegree x j := by
  rw [← sum_distinct_eq_sum_mul_triadCensus x (fun a _ c _ _ _ ↦ a.toNat * c.toNat) _
    (by decide), ← sum_mutual, ← sum_add_distrib]
  simp only [outDegree, inDegree, mul_comm (∑ j, entry x _ j), sum_mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin g)))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← Fintype.sum_ite_eq i fun _ ↦ entry x i j * entry x j i, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [entry_self]
  rcases eq_or_ne j l with rfl | hjl
  · simp [entry_self, hij]
  rcases eq_or_ne i l with rfl | hil
  · simp
  · simp [hij, hjl, hil, entry]

/-! ### The values that determine the summary statistics -/

private lemma sum_inDegree (x : AdjMatrix g) : ∑ j, inDegree x j = edges x := sum_comm

private lemma meanDegree_eq (x : AdjMatrix g) : meanDegree x = edges x / g := by
  rw [meanDegree, ← Nat.cast_sum, sum_inDegree]

/-- The mean product of deviations, for two sequences with the mean `m`. -/
private lemma sum_sub_mul_sub_div {a b : Fin g → ℕ} {m : ℝ} (hg : 0 < g)
    (ha : (∑ i, (a i : ℝ)) / g = m) (hb : (∑ i, (b i : ℝ)) / g = m) :
    (∑ i, ((a i : ℝ) - m) * (b i - m)) / g = ((∑ i, a i * b i : ℕ) : ℝ) / g - m ^ 2 := by
  have hg' : (g : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hg'] at ha hb
  have h (i) : ((a i : ℝ) - m) * (b i - m) = a i * b i - m * a i - m * b i + m ^ 2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hb, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

private lemma mean_inDegree (x : AdjMatrix g) : (∑ i, (inDegree x i : ℝ)) / g = meanDegree x := rfl

private lemma mean_outDegree (x : AdjMatrix g) :
    (∑ i, (outDegree x i : ℝ)) / g = meanDegree x := by
  rw [meanDegree_eq, ← Nat.cast_sum]
  rfl

private lemma varIn_eq (hg : 0 < g) (x : AdjMatrix g) :
    varIn x = ((∑ j, inDegree x j ^ 2 : ℕ) : ℝ) / g - meanDegree x ^ 2 := by
  simp only [varIn, sq (_ - _), sq (inDegree x _)]
  exact sum_sub_mul_sub_div hg (mean_inDegree x) (mean_inDegree x)

private lemma varOut_eq (hg : 0 < g) (x : AdjMatrix g) :
    varOut x = ((∑ i, outDegree x i ^ 2 : ℕ) : ℝ) / g - meanDegree x ^ 2 := by
  simp only [varOut, sq (_ - _), sq (outDegree x _)]
  exact sum_sub_mul_sub_div hg (mean_outDegree x) (mean_outDegree x)

/-- The covariance of the out-degree and the in-degree is the product of `COR(out, in)` and the
standard deviations, also when one of these is 0. -/
private lemma corOutIn_mul_sqrt (hg : 0 < g) (x : AdjMatrix g) :
    corOutIn x * √(varOut x * varIn x) =
      ((∑ i, outDegree x i * inDegree x i : ℕ) : ℝ) / g - meanDegree x ^ 2 := by
  rw [← sum_sub_mul_sub_div hg (mean_outDegree x) (mean_inDegree x), corOutIn]
  refine div_mul_cancel_of_imp fun h ↦ ?_
  have h1 : varOut x * varIn x = 0 := by
    refine (Real.sqrt_eq_zero ?_).1 h
    unfold varOut varIn
    positivity
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun i ↦ (outDegree x i : ℝ) - meanDegree x)
    fun i ↦ (inDegree x i : ℝ) - meanDegree x
  have hg' : (g : ℝ) ≠ 0 := by positivity
  have h3 : (∑ i, ((outDegree x i : ℝ) - meanDegree x) ^ 2) *
      ∑ i, ((inDegree x i : ℝ) - meanDegree x) ^ 2 = 0 := by
    rw [varOut, varIn, div_mul_div_comm, div_eq_zero_iff] at h1
    exact h1.resolve_right (mul_ne_zero hg' hg')
  rw [h3] at h2
  rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)), zero_div]

/-- Two digraphs have the same five summary statistics if and only if they have the same values of
`M`, `X_{++}`, `∑_j X_{+j}²`, `∑_i X_{i+}²` and `∑_i X_{i+} X_{+i}`. -/
private lemma mem_sameSummary_iff (x y : AdjMatrix g) : y ∈ sameSummary x ↔
    mutuals y = mutuals x ∧ edges y = edges x ∧
      ∑ j, inDegree y j ^ 2 = ∑ j, inDegree x j ^ 2 ∧
      ∑ i, outDegree y i ^ 2 = ∑ i, outDegree x i ^ 2 ∧
      ∑ i, outDegree y i * inDegree y i = ∑ i, outDegree x i * inDegree x i := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [Subsingleton.elim y x, sameSummary]
  have hg' : (g : ℝ) ≠ 0 := by positivity
  have hdiv (a b : ℕ) (m : ℝ) : (a : ℝ) / g - m = b / g - m ↔ a = b := by
    rw [sub_left_inj, div_left_inj₀ hg', Nat.cast_inj]
  have hmean : meanDegree y = meanDegree x ↔ edges y = edges x := by
    rw [meanDegree_eq, meanDegree_eq, div_left_inj₀ hg', Nat.cast_inj]
  simp only [sameSummary, mem_filter_univ]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, hmean.1 h2, ?_, ?_, ?_⟩
    · rwa [varIn_eq hg, varIn_eq hg, h2, hdiv] at h3
    · rwa [varOut_eq hg, varOut_eq hg, h2, hdiv] at h4
    · have h := corOutIn_mul_sqrt hg y
      rwa [h3, h4, h5, corOutIn_mul_sqrt hg x, h2, hdiv, eq_comm] at h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h2' := hmean.2 h2
    have h3' : varIn y = varIn x := by rw [varIn_eq hg, varIn_eq hg, h2', h3]
    have h4' : varOut y = varOut x := by rw [varOut_eq hg, varOut_eq hg, h2', h4]
    refine ⟨h1, h2', h3', h4', ?_⟩
    rw [corOutIn, corOutIn, sum_sub_mul_sub_div hg (mean_outDegree y) (mean_inDegree y),
      sum_sub_mul_sub_div hg (mean_outDegree x) (mean_inDegree x), h2', h3', h4', h5]

/-! ### The rank of the covariance matrix -/

private lemma sameSummary_card_pos (x : AdjMatrix g) : (0 : ℝ) < #(sameSummary x) := by
  have h : x ∈ sameSummary x := by simp [mem_sameSummary_iff]
  exact_mod_cast card_pos.2 ⟨x, h⟩

/-- A weighting vector `w` with `w'T` constant given the summary statistics is in the kernel of the
covariance matrix. -/
private lemma censusCovariance_mulVec_eq_zero (x : AdjMatrix g) (w : Fin 16 → ℕ) (c : ℕ)
    (h : ∀ y ∈ sameSummary x, ∑ k, w k * triadCensus y k = c) :
    censusCovariance x *ᵥ (fun k ↦ (w k : ℝ)) = 0 := by
  have hN := (sameSummary_card_pos x).ne'
  have hT (y) (hy : y ∈ sameSummary x) : ∑ k, (w k : ℝ) * triadCensus y k = c := by
    exact_mod_cast h y hy
  have hμ : ∑ k, (w k : ℝ) * censusMean x k = c := by
    have h1 := (weighted_census_moments x fun k ↦ (w k : ℝ)).1
    simp only [dotProduct] at h1
    rw [h1, sum_congr rfl hT, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]
  ext k
  simp only [mulVec, dotProduct, censusCovariance, of_apply, Pi.zero_apply, div_mul_eq_mul_div,
    ← sum_div, sum_mul]
  rw [sum_comm, sum_eq_zero, zero_div]
  intro y hy
  have h1 (l) : ((triadCensus y k : ℝ) - censusMean x k) * (triadCensus y l - censusMean x l) *
      w l =
        (triadCensus y k - censusMean x k) * (w l * triadCensus y l - w l * censusMean x l) := by
    ring
  simp only [h1, ← mul_sum, sum_sub_distrib, hT y hy, hμ, sub_self, mul_zero]

/-- The six weighting vectors, as the columns of a matrix. -/
private def conditionWeights : Matrix (Fin 16) (Fin 6) ℕ :=
  .of fun k ↦ ![1, mutualWeights k, edgeWeights k, inWeights k, outWeights k, pathWeights k]

/-- Twice a left inverse of `conditionWeights`. -/
private def conditionInverse : Matrix (Fin 6) (Fin 16) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, -4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The six weighting vectors are linearly independent. -/
private lemma conditionInverse_mul :
    conditionInverse * conditionWeights.map (Nat.cast : ℕ → ℤ) = 2 := by
  decide +kernel

/-- A matrix of integers with twice a left inverse, or twice a right inverse, has full rank. -/
private lemma le_rank_of_mul_eq_two {m n : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    {B : Matrix (Fin m) (Fin n) ℤ} (h : A * B = 2) :
    n ≤ (A.map (Int.cast : ℤ → ℝ)).rank ∧ n ≤ (B.map (Int.cast : ℤ → ℝ)).rank := by
  have h1 : A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 2 := by
    have h2 := congrArg (Int.castRingHom ℝ).mapMatrix h
    rw [map_ofNat, RingHom.mapMatrix_apply, Matrix.map_mul] at h2
    exact h2
  have h2 : (2 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    have h3 : IsUnit (2 : Matrix (Fin n) (Fin n) ℝ) := by
      have := (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℝ))).map
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ))
      rwa [map_ofNat] at this
    rw [rank_of_isUnit _ h3, Fintype.card_fin]
  exact ⟨h2.symm.trans_le (h1 ▸ rank_mul_le_left _ _),
    h2.symm.trans_le (h1 ▸ rank_mul_le_right _ _)⟩

/-- **p. 44** (`holland1981:eq:64:df`): when `μ` and `Σ` are the conditional moments of `T` given
`M`, `X̄`, `V(in)`, `V(out)` and `COR(out, in)`, there are at most `16 - 1 - 5 = 10` degrees of
freedom. -/
theorem rank_censusCovariance_le (x : AdjMatrix g) :
    (censusCovariance x).rank ≤ 16 - 1 - 5 := by
  have h0 : censusCovariance x * conditionWeights.map (Nat.cast : ℕ → ℝ) = 0 := by
    have h (w : Fin 16 → ℕ) (c : ℕ) (h : ∀ y ∈ sameSummary x, ∑ k, w k * triadCensus y k = c) (k) :
        (censusCovariance x *ᵥ (fun k ↦ (w k : ℝ))) k = 0 :=
      congrFun (censusCovariance_mulVec_eq_zero x w c h) k
    have hS (y) := (mem_sameSummary_iff x y).1
    ext k j
    fin_cases j
    · exact h (fun _ ↦ 1) (g.choose 3) (fun y _ ↦ by simp [sum_triadCensus]) k
    · refine h mutualWeights ((g - 2) * (2 * mutuals x)) (fun y hy ↦ ?_) k
      rw [sum_mutualWeights, (hS y hy).1]
    · refine h edgeWeights ((g - 2) * edges x) (fun y hy ↦ ?_) k
      rw [sum_edgeWeights, (hS y hy).2.1]
    · refine h inWeights (∑ j, inDegree x j ^ 2 - edges x) (fun y hy ↦ ?_) k
      rw [← (hS y hy).2.1, ← (hS y hy).2.2.1, ← sum_inWeights, Nat.add_sub_cancel]
    · refine h outWeights (∑ i, outDegree x i ^ 2 - edges x) (fun y hy ↦ ?_) k
      rw [← (hS y hy).2.1, ← (hS y hy).2.2.2.1, ← sum_outWeights, Nat.add_sub_cancel]
    · refine h pathWeights (∑ i, outDegree x i * inDegree x i - 2 * mutuals x) (fun y hy ↦ ?_) k
      rw [← (hS y hy).1, ← (hS y hy).2.2.2.2, ← sum_pathWeights, Nat.add_sub_cancel]
  have h1 := rank_add_rank_le_card_of_mul_eq_zero h0
  have h2 := (le_rank_of_mul_eq_two conditionInverse_mul).2
  rw [Matrix.map_map] at h2
  have h3 : (Int.cast : ℤ → ℝ) ∘ (Nat.cast : ℕ → ℤ) = Nat.cast := by
    ext
    simp
  rw [h3] at h2
  rw [Fintype.card_fin] at h1
  omega

/-- Eleven digraphs on six nodes with the same summary statistics: each has three mutual pairs and
eleven edges. -/
private def witness : Fin 11 → AdjMatrix 6 :=
  ![ofEdges [(0, 2), (0, 4), (1, 0), (1, 2), (2, 0), (2, 4), (4, 0), (4, 1), (4, 2), (4, 5),
      (5, 1)],
    ofEdges [(1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 4), (3, 4), (4, 0), (4, 1), (4, 2),
      (5, 1)],
    ofEdges [(0, 1), (0, 2), (0, 4), (0, 5), (1, 0), (1, 4), (2, 1), (2, 4), (4, 0), (4, 2),
      (5, 1)],
    ofEdges [(0, 3), (1, 3), (2, 3), (3, 0), (3, 2), (3, 4), (3, 5), (4, 3), (5, 1), (5, 2),
      (5, 4)],
    ofEdges [(0, 3), (0, 5), (1, 5), (2, 0), (2, 5), (4, 0), (4, 5), (5, 1), (5, 2), (5, 3),
      (5, 4)],
    ofEdges [(0, 3), (1, 5), (2, 3), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 3),
      (5, 3)],
    ofEdges [(0, 5), (1, 0), (1, 3), (1, 5), (3, 0), (3, 1), (3, 5), (4, 0), (5, 1), (5, 3),
      (5, 4)],
    ofEdges [(1, 4), (1, 5), (2, 1), (2, 3), (2, 4), (2, 5), (3, 1), (4, 1), (4, 2), (5, 2),
      (5, 4)],
    ofEdges [(0, 5), (1, 4), (2, 1), (2, 3), (2, 4), (3, 4), (4, 0), (4, 2), (4, 3), (4, 5),
      (5, 4)],
    ofEdges [(0, 5), (1, 0), (1, 2), (1, 3), (2, 1), (2, 3), (2, 5), (3, 5), (5, 1), (5, 2),
      (5, 3)],
    ofEdges [(0, 5), (1, 3), (1, 5), (3, 2), (3, 5), (4, 0), (4, 5), (5, 1), (5, 2), (5, 3),
      (5, 4)]]

/-- The differences of the triad censuses of the digraphs `y 1, …, y 10` from that of `y 0`. -/
private noncomputable def censusDifferences (y : Fin 11 → AdjMatrix g) :
    Matrix (Fin 10) (Fin 16) ℤ :=
  .of fun i k ↦ (triadCensus (y i.succ) k : ℤ) - triadCensus (y 0) k

/-- Twice a right inverse of the matrix of the differences of the triad censuses. -/
private def differencesInverse : Matrix (Fin 16) (Fin 10) ℤ :=
  !![-4, 14, -5, 6, 11, -10, 0, -14, 4, 4;
    -3, 9, -1, 1, 8, -5, 3, -12, -2, 6;
    -1, 5, -1, 1, 4, -3, 1, -6, 0, 2;
    -2, 6, 2, -2, 6, -2, 4, -10, -6, 6;
    -2, 6, 4, -4, 6, 0, 8, -14, -10, 10;
    -2, 6, 2, -2, 6, -2, 4, -12, -6, 8;
    0, 2, 2, -2, 2, 0, 4, -6, -4, 4;
    0, 2, -2, 2, 2, -2, -2, 0, 2, -2;
    -2, 2, 6, -6, 4, 2, 10, -12, -12, 10;
    -2, 2, 2, -2, 4, 0, 2, -8, -4, 6;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- There are eleven digraphs with the same summary statistics and affinely independent triad
censuses. -/
private lemma exists_censusDifferences_mul : ∃ y : Fin 11 → AdjMatrix 6,
    (∀ i, y i ∈ sameSummary (y 0)) ∧ censusDifferences y * differencesInverse = 2 := by
  refine ⟨witness, fun i ↦ ?_, ?_⟩
  · rw [mem_sameSummary_iff]
    revert i
    decide +kernel
  · have h (y : Fin 11 → AdjMatrix 6) : censusDifferences y = .of fun i k ↦
        (triadCensus (y i.succ) k : ℤ) - triadCensus (y 0) k := rfl
    simp only [h, triadCensus_eq_sum]
    decide +kernel

/-- If `w` is in the kernel of the covariance matrix, `w'T` is constant given the summary
statistics. -/
private lemma dotProduct_triadCensus_eq {x : AdjMatrix g} {w : Fin 16 → ℝ}
    (hw : censusCovariance x *ᵥ w = 0) {y : AdjMatrix g} (hy : y ∈ sameSummary x) :
    w ⬝ᵥ (fun k ↦ (triadCensus y k : ℝ)) = w ⬝ᵥ censusMean x := by
  have h := (weighted_census_moments x w).2
  rw [hw, dotProduct_zero, eq_comm, div_eq_zero_iff,
    or_iff_left (sameSummary_card_pos x).ne', sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h y hy))

/-- The rank of the covariance matrix is ten if there are eleven digraphs with the same summary
statistics and with affinely independent triad censuses. -/
private lemma exists_rank_eq_of_exists (h : ∃ y : Fin 11 → AdjMatrix g,
    (∀ i, y i ∈ sameSummary (y 0)) ∧ censusDifferences y * differencesInverse = 2) :
    ∃ x : AdjMatrix g, (censusCovariance x).rank = 16 - 1 - 5 := by
  obtain ⟨y, hmem, hy⟩ := h
  refine ⟨y 0, le_antisymm (rank_censusCovariance_le _) ?_⟩
  set C := censusCovariance (y 0)
  set D := (censusDifferences y).map (Int.cast : ℤ → ℝ) with hD
  have hker : LinearMap.ker C.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    ext i
    have h (j) := dotProduct_triadCensus_eq hw (hmem j)
    have h1 := (h i.succ).trans (h 0).symm
    rw [← sub_eq_zero, ← dotProduct_sub] at h1
    rw [mulVec, dotProduct_comm, Pi.zero_apply, ← h1]
    congr 1
    ext k
    simp only [hD, map_apply, censusDifferences, of_apply, Pi.sub_apply]
    push_cast
    rfl
  have h1 := Submodule.finrank_mono hker
  have h2 := C.mulVecLin.finrank_range_add_finrank_ker
  have h3 := D.mulVecLin.finrank_range_add_finrank_ker
  have h4 : 10 ≤ D.rank := (le_rank_of_mul_eq_two hy).1
  rw [finrank_range_mulVecLin] at h2 h3
  omega

/-- **p. 44** (`holland1981:eq:64:df-attained`): there are digraphs for which the number of degrees
of freedom is ten. -/
theorem exists_rank_censusCovariance_eq :
    ∃ x : AdjMatrix 6, (censusCovariance x).rank = 16 - 1 - 5 :=
  exists_rank_eq_of_exists exists_censusDifferences_mul

end Holland1981
