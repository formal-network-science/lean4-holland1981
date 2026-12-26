module

public import Holland1981.Sampson.Fit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The parameters of the certificate for Sampson's data

The logarithms of the factors of `Holland1981/Sampson/Certificate.lean`, to within `2 · 10⁻⁵`, and
from them the parameters `ρ`, `θ`, `α_i` and `β_j`. -/

@[expose] public section

namespace Holland1981.Certificate

open Finset

/-- A logarithm to within `2 · 10⁻⁵`, from the bounds of the exponential function by its Taylor
polynomial. -/
private lemma abs_log_sub_le {y : ℝ} (hy : 0 < y) (p q : ℕ) {f : ℝ} (h0 : 2e-5 ≤ f)
    (h1 : f + 2e-5 ≤ 1)
    (hlo : 2.7182818286 ^ q * (∑ k ∈ range 9, (f - 2e-5) ^ k / k.factorial +
      (f - 2e-5) ^ 9 * (9 + 1) / (Nat.factorial 9 * 9)) ≤ y * 2.7182818283 ^ p)
    (hhi : y * 2.7182818286 ^ p ≤
      2.7182818283 ^ q * ∑ k ∈ range 9, (f + 2e-5) ^ k / k.factorial) :
    |Real.log y - (q - p + f)| ≤ 2e-5 := by
  have e1 : ∀ n : ℕ, (2.7182818283 : ℝ) ^ n ≤ Real.exp n := fun n ↦ by
    rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have e2 : ∀ n : ℕ, Real.exp n ≤ (2.7182818286 : ℝ) ^ n := fun n ↦ by
    rw [← mul_one (n : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le n
  have h2 : 0 ≤ f - 2e-5 := by linarith
  have h3 : f - 2e-5 ≤ 1 := by linarith
  have h4 := Real.exp_bound' h2 h3 (n := 9) (by norm_num)
  have h5 := Real.sum_le_exp_of_nonneg (x := f + 2e-5) (by linarith) 9
  have h6 : Real.exp (q + (f - 2e-5)) ≤ Real.exp (Real.log y + p) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hy]
    refine le_trans (mul_le_mul (e2 q) h4 (Real.exp_pos _).le (by positivity)) (le_trans ?_
      (mul_le_mul_of_nonneg_left (e1 p) hy.le))
    exact_mod_cast hlo
  have h7 : Real.exp (Real.log y + p) ≤ Real.exp (q + (f + 2e-5)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hy]
    exact (mul_le_mul_of_nonneg_left (e2 p) hy.le).trans (hhi.trans
      (mul_le_mul (e1 q) h5 (sum_nonneg fun k _ ↦ by positivity) (Real.exp_pos _).le))
  rw [Real.exp_le_exp] at h6 h7
  rw [abs_le]
  constructor <;> linarith

/-- The logarithm of a natural number in units of `10⁻¹⁸`, to within `2 · 10⁻⁵`. -/
private lemma abs_log_natCast_sub_le (n p q : ℕ) {f c : ℝ} (h : 0 < n ∧ (q - p + f : ℝ) = c ∧
    2e-5 ≤ f ∧ f + 2e-5 ≤ 1 ∧
    2.7182818286 ^ q * (∑ k ∈ range 9, (f - 2e-5) ^ k / k.factorial +
      (f - 2e-5) ^ 9 * (9 + 1) / (Nat.factorial 9 * 9)) ≤ (n / 10 ^ 18 : ℝ) * 2.7182818283 ^ p ∧
    (n / 10 ^ 18 : ℝ) * 2.7182818286 ^ p ≤
      2.7182818283 ^ q * ∑ k ∈ range 9, (f + 2e-5) ^ k / k.factorial) :
    |Real.log (n / 10 ^ 18) - c| ≤ 2e-5 := by
  obtain ⟨hn, hc, h0, h1, hlo, hhi⟩ := h
  rw [← hc]
  exact abs_log_sub_le (by positivity) p q h0 h1 hlo hhi

/-- The logarithms of the factors of the rows, rounded. -/
noncomputable def logOutOdds : Fin 18 → ℝ :=
  ![-1.34654, -3.24567, -2.80560, -2.27880, -2.80560, -2.27880, -2.27880, -3.24567, -2.80560,
    -3.24567, -2.27880, -2.27880, -3.03861, -2.00783, -2.27880, -2.02345, -2.27880, -2.54934]

/-- The logarithms of the factors of the columns, rounded, with 0 for the first. -/
noncomputable def logInOdds : Fin 18 → ℝ :=
  ![0, 1.25246, 0.48856, -0.61895, 0.48856, -0.61895, -0.61895, 1.25246, 0.48856, 1.25246,
    -0.61895, -0.61895, 0.89683, -1.53480, -0.61895, -0.25322, -0.61895, 0.00078]

theorem abs_log_outOdds_sub_le (i : Fin 18) :
    |Real.log (outOdds i / 10 ^ 18) - logOutOdds i| ≤ 2e-5 := by
  have h1 := abs_log_natCast_sub_le 260139773451794297 2 0 (f := 0.65346) (c := -1.34654)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h2 := abs_log_natCast_sub_le 38942511340680770 4 0 (f := 0.75433) (c := -3.24567)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h3 := abs_log_natCast_sub_le 60470208759670080 3 0 (f := 0.19440) (c := -2.80560)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h4 := abs_log_natCast_sub_le 102406827390671205 3 0 (f := 0.72120) (c := -2.27880)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h5 := abs_log_natCast_sub_le 47901336855930464 4 0 (f := 0.96139) (c := -3.03861)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h6 := abs_log_natCast_sub_le 134280306360417718 3 0 (f := 0.99217) (c := -2.00783)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h7 := abs_log_natCast_sub_le 132198442003323931 3 0 (f := 0.97655) (c := -2.02345)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h8 := abs_log_natCast_sub_le 78133341803070753 3 0 (f := 0.45066) (c := -2.54934)
    (by norm_num [sum_range_succ, Nat.factorial])
  fin_cases i
  exacts [h1, h2, h3, h4, h3, h4, h4, h2, h3, h2, h4, h4, h5, h6, h4, h7, h4, h8]

theorem abs_log_inOdds_sub_le (j : Fin 18) (hj : j ≠ 0) :
    |Real.log (inOdds j / 10 ^ 18) - logInOdds j| ≤ 2e-5 := by
  have h1 := abs_log_natCast_sub_le 3498952350094339698 0 1 (f := 0.25246) (c := 1.25246)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h2 := abs_log_natCast_sub_le 1629967144472713342 0 0 (f := 0.48856) (c := 0.48856)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h3 := abs_log_natCast_sub_le 538509055742693878 1 0 (f := 0.38105) (c := -0.61895)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h4 := abs_log_natCast_sub_le 2451813167330859120 0 0 (f := 0.89683) (c := 0.89683)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h5 := abs_log_natCast_sub_le 215498818007457530 2 0 (f := 0.46520) (c := -1.53480)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h6 := abs_log_natCast_sub_le 776299070127078877 1 0 (f := 0.74678) (c := -0.25322)
    (by norm_num [sum_range_succ, Nat.factorial])
  have h7 := abs_log_natCast_sub_le 1000776172124412216 0 0 (f := 0.00078) (c := 0.00078)
    (by norm_num [sum_range_succ, Nat.factorial])
  fin_cases j
  exacts [absurd rfl hj, h1, h2, h3, h2, h3, h3, h1, h2, h1, h3, h3, h4, h5, h3, h6, h3, h7]

theorem abs_log_oddsRatio_sub_le : |Real.log (oddsRatio / 10 ^ 18) - 3.15292| ≤ 2e-5 :=
  abs_log_natCast_sub_le 23404225164246814756 0 3 (f := 0.15292) (c := 3.15292)
    (by norm_num [sum_range_succ, Nat.factorial])

/-- The logarithms of the factors of the columns of the nodes 16 and 18, for `ρ = 0`. -/
theorem abs_log_inOddsZero_sub_le :
    |Real.log (inOddsZero 15 / 10 ^ 18) - 0.02340| ≤ 2e-5 ∧
      |Real.log (inOddsZero 17 / 10 ^ 18) - -0.00226| ≤ 2e-5 :=
  ⟨abs_log_natCast_sub_le 1023675188556112588 0 0 (f := 0.02340) (c := 0.02340)
    (by norm_num [sum_range_succ, Nat.factorial]),
    abs_log_natCast_sub_le 997739518552700431 1 0 (f := 0.99774) (c := -0.00226)
    (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem abs_meanRow_sub_le : |meanRow outOdds - -2.50395| ≤ 3e-5 := by
  have h : |∑ i, (Real.log (outOdds i / 10 ^ 18) - logOutOdds i)| ≤ 18 * 2e-5 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ abs_log_outOdds_sub_le i).trans (by simp))
  have h1 : ∑ i, logOutOdds i = -45.07118 := by
    norm_num [logOutOdds, Fin.sum_univ_succ]
  rw [sum_sub_distrib, h1] at h
  rw [meanRow, abs_le] at *
  constructor <;> linarith

theorem abs_meanCol_sub_le : |meanCol inOdds| ≤ 3e-5 := by
  have hcard : #{j : Fin 18 | j ≠ 0} = 17 := by decide
  have h : |∑ j with j ≠ 0, (Real.log (inOdds j / 10 ^ 18) - logInOdds j)| ≤ 17 * 2e-5 := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun j hj ↦ abs_log_inOdds_sub_le j (by simpa using hj)).trans ?_)
    rw [sum_const, hcard, nsmul_eq_mul]
    norm_num
  have h1 : ∑ j with j ≠ 0, logInOdds j = 0 := by
    norm_num [logInOdds, Fin.sum_univ_succ, sum_filter]
  rw [sum_sub_distrib, h1] at h
  rw [meanCol, abs_le] at *
  constructor <;> linarith

private lemma weights_pos {a b : Fin 18 → ℕ} {R : ℕ} (h : IsNearFit a b R) (hR : 0 < R) :
    (0 : ℝ) < dataWeight a b R ∧ (0 : ℝ) < weightTotal a b R := by
  have h1 := lik_pos (params a b R)
  rw [lik_params h hR] at h1
  rcases div_pos_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2.1 (Nat.cast_nonneg _).not_gt

/-- The logarithm of the ratio of the likelihoods of the two members. -/
theorem log_lik_sub_log_lik :
    Real.log (lik freeParams) - Real.log (lik zeroParams) ∈ Set.Icc 15.203 15.2074 := by
  have hR : 0 < oddsRatio := by decide +kernel
  obtain ⟨h1, h2⟩ := likelihood_ratio_bounds
  obtain ⟨p1, p2⟩ := weights_pos isNearFit hR
  obtain ⟨p3, p4⟩ := weights_pos isNearFit_zero (by positivity)
  have e (y : ℝ) : Real.exp (15 + y) = Real.exp 1 ^ 15 * Real.exp y := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  rw [← Real.log_div (lik_pos _).ne' (lik_pos _).ne', freeParams, zeroParams,
    lik_params isNearFit hR, lik_params isNearFit_zero (by positivity), div_div_div_eq]
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity), show (15.203 : ℝ) = 15 + 0.203 by norm_num, e]
    have h3 := Real.exp_bound' (x := 0.203) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have h4 : Real.exp 0.203 ≤ 1.2251 :=
      h3.trans (by norm_num [sum_range_succ, Nat.factorial])
    have h5 : Real.exp 1 ^ 15 ≤ 2.7182818286 ^ 15 := by
      gcongr
      exact Real.exp_one_lt_d9.le
    refine (mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)).trans ?_
    refine le_trans (by norm_num : (_ : ℝ) ≤ 4010000) ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h1
  · rw [Real.log_le_iff_le_exp (by positivity), show (15.2074 : ℝ) = 15 + 0.2074 by norm_num, e]
    have h3 := Real.sum_le_exp_of_nonneg (x := 0.2074) (by norm_num) 6
    have h4 : 1.230474 ≤ Real.exp 0.2074 :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) h3
    have h5 : 2.7182818283 ^ 15 ≤ Real.exp 1 ^ 15 := by
      gcongr
      exact Real.exp_one_gt_d9.le
    refine le_trans ?_ (mul_le_mul h5 h4 (by norm_num) (by positivity))
    refine le_trans ?_ (by norm_num : (4022000 : ℝ) ≤ _)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h2

end Holland1981.Certificate
