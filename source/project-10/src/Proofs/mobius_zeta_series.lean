module

public import Proofs.discriminant_volume_counting
import Mathlib.NumberTheory.LSeries.Dirichlet

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open ArithmeticFunction

private noncomputable def moebius_over_n_pow_10 (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) ^ 10

private lemma zeta_10_as_real_series : LSeries 1 10 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 10 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    simp

private lemma mobius_zeta_series_identity :
    LSeries (fun n => (moebius n : ℂ)) 10 = ((∑' n, moebius_over_n_pow_10 n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [moebius_over_n_pow_10]
  · rw [LSeries.term_of_ne_zero hn, moebius_over_n_pow_10]
    push_cast
    simp

private lemma zeta_10_series_value : ∑' n : ℕ, 1 / (n : ℝ) ^ 10 = zeta_sum_10 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num)).tsum_eq_zero_add, zeta_sum_10]
  simp

private lemma mobius_zeta_product_one : zeta_sum_10 * ∑' n, moebius_over_n_pow_10 n = 1 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [zeta_10_as_real_series, mobius_zeta_series_identity, zeta_10_series_value] at h
  exact_mod_cast h


private lemma tail_bound_pow10 (n : ℕ) : |moebius_over_n_pow_10 n| ≤ 1 / (n : ℝ) ^ 10 := by
  rw [moebius_over_n_pow_10, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]
  gcongr
  exact_mod_cast abs_moebius_le_one

private lemma mobius_over_n_pow_10_summable : Summable moebius_over_n_pow_10 :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).of_norm_bounded tail_bound_pow10

private lemma one_div_pow10_le_one_div_pow9_diff {e : ℝ} (he : 0 < e) :
    1 / (e + 1) ^ 10 ≤ 1 / e ^ 9 - 1 / (e + 1) ^ 9 := by
  have key : e ^ 9 * (e + 2) ≤ (e + 1) ^ 10 := by
    have : (e + 1) ^ 10 = e ^ 9 * (e + 2) + (8 * e ^ 9 + 45 * e ^ 8 + 120 * e ^ 7 + 210 * e ^ 6 +
        252 * e ^ 5 + 210 * e ^ 4 + 120 * e ^ 3 + 45 * e ^ 2 + 10 * e + 1) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos he 9, pow_pos (by linarith : (0 : ℝ) < e + 1) 9]

private lemma partial_sum_pow10_bound {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10
      ≤ ∑ k ∈ Finset.range N, (1 / ((M : ℝ) + k) ^ 9 - 1 / ((M : ℝ) + (k + 1 : ℕ)) ^ 9) := by
        refine Finset.sum_le_sum fun k _ => ?_
        push_cast
        rw [show (k : ℝ) + (M + 1) = M + k + 1 by ring, show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        exact one_div_pow10_le_one_div_pow9_diff (by positivity)
    _ = 1 / (M : ℝ) ^ 9 - 1 / ((M : ℝ) + N) ^ 9 := by
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((M : ℝ) + k) ^ 9)]
        simp
    _ ≤ 1 / (M : ℝ) ^ 9 := sub_le_self _ (by positivity)

private lemma tail_sum_pow10_bound {M : ℕ} (hM : 1 ≤ M) :
    |∑' k, moebius_over_n_pow_10 (k + (M + 1))| ≤ 1 / (M : ℝ) ^ 9 := by
  have hb : Summable fun k : ℕ => 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 10) (M + 1)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : Summable fun k => moebius_over_n_pow_10 (k + (M + 1)) :=
    (summable_nat_add_iff (f := moebius_over_n_pow_10) (M + 1)).2 mobius_over_n_pow_10_summable
  have bm_def : ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (partial_sum_pow10_bound hM)
  have hab (k : ℕ) := abs_le.1 (tail_bound_pow10 (k + (M + 1)))
  rw [abs_le]
  constructor
  · have := hb.neg.tsum_le_tsum (fun k => (hab k).1) ha
    rw [tsum_neg] at this
    linarith
  · linarith [ha.tsum_le_tsum (fun k => (hab k).2) hb]

theorem zeta_partial_sum_convergence_abc_discriminant_gcd_3 : zeta_partial_sum_convergence_abc_discriminant_gcd_2 := by
  intro M hM
  have hS : 1 / zeta_sum_10 = ∑' n, moebius_over_n_pow_10 n :=
    (eq_one_div_of_mul_eq_one_right mobius_zeta_product_one).symm
  have hsplit := mobius_over_n_pow_10_summable.sum_add_tsum_nat_add (M + 1)
  have h_card_icc : ∑ d ∈ Finset.Icc 1 M, (moebius d : ℝ) / (d : ℝ) ^ 10 =
      ∑ d ∈ Finset.range (M + 1), moebius_over_n_pow_10 d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp [moebius_over_n_pow_10]
    rfl
  rw [h_card_icc, hS, ← hsplit, sub_add_cancel_left, abs_neg]
  exact tail_sum_pow10_bound hM

end valuation_height_bounds_4.abc_discriminant_gcd
