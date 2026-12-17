module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.pairwise_approximation

theorem setup_bounds_T_lo {T Θ : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) ∧ 4 * Θ + 1 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (pow_pos h_cast_nonneg_4 _) hT
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_mul_le_26 : s ^ 2000 = T := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_split_surjective : Θ ^ 3 ≤ s := by
    have h1 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) ≤ s := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (Θ ^ 6000) ^ (1 / 2000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
      norm_num
    rw [h2] at h1
    exact h1
  have theta_cubed_bound : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_det_norm_lower_bound : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_dual_pair : 1000000 ≤ s := by norm_num at h_det_norm_lower_bound; linarith
  have h_log_abs_norm : Real.log T ≤ 2000 * s := by
    rw [← h_mul_le_26, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs0
    push_cast
    linarith
  have cumulative_implication : 4 * s ^ 2 ≤ T := by
    rw [← h_mul_le_26]
    have h4 : s ≤ s ^ 1998 := le_self_pow₀ (by linarith) (by norm_num)
    calc 4 * s ^ 2 ≤ s ^ 1998 * s ^ 2 := by nlinarith [pow_pos hs0 2]
      _ = s ^ 2000 := by ring
  have hss : 1000000 * s ≤ s ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← pfaffian_as_determinant_of_submatrix]
    nlinarith
  · rw [← pfaffian_as_determinant_of_submatrix]
    nlinarith
  · rw [← pfaffian_as_determinant_of_submatrix]
    linarith

theorem existence_large_smooth_number {T Θ b : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 6000 ≤ T) (hb : b ≤ 3 * Θ) (q : ℕ) (zero_character_bounded_denominator : 0 < q)
    (hq : Real.log q ≤ Θ) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ b ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) ∧
      Real.log Q ≤ T / 4 := by
  obtain ⟨_, h2, h3⟩ := setup_bounds_T_lo hΘ hT
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ (by linarith)) hT
  have valuation_subring_integral : 0 < T := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast zero_character_bounded_denominator
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have h_q_exists_3 : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set L := Real.log ((q : ℝ) * T ^ 10) + max b 0 with hL
  have h_log_nonneg_59 : 0 ≤ Real.log ((q : ℝ) * T ^ 10) := Real.log_nonneg h_q_exists_3
  have hmax : 0 ≤ max b 0 := le_max_right _ _
  have l_pos : 0 ≤ L := by linarith
  have h_exp_eq_abs_norm : (q : ℝ) * T ^ 10 ≤ Real.exp L := by
    rw [hL, Real.exp_add, Real.exp_log (by linarith)]
    have : 1 ≤ Real.exp (max b 0) := Real.one_le_exp hmax
    nlinarith
  have h_poly_ineq_6 : 1 ≤ Real.exp L := Real.one_le_exp l_pos
  have hQ : Real.exp L ≤ (⌈Real.exp L⌉₊ : ℝ) := Nat.le_ceil _
  have log_q_upper_bound_2 : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos L).le
  have h_log_height_nonneg_2 : (0 : ℝ) < ⌈Real.exp L⌉₊ := lt_of_lt_of_le (Real.exp_pos L) hQ
  have h_log_discr : L ≤ Real.log ⌈Real.exp L⌉₊ := by
    have := Real.log_le_log (Real.exp_pos L) hQ
    rwa [Real.log_exp] at this
  have h_log_height_eq_3 : Real.log ⌈Real.exp L⌉₊ ≤ L + 1 := by
    have h1 : (⌈Real.exp L⌉₊ : ℝ) ≤ 2 * Real.exp L := by linarith
    have h2' := Real.log_le_log h_log_height_nonneg_2 h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at h2'
    have t_sq_le_iterate_113 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hLU : L ≤ 4 * Θ + 10 * Real.log T := by
    have e : Real.log ((q : ℝ) * T ^ 10) = Real.log q + 10 * Real.log T := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast
      ring
    have m_ge_three : max b 0 ≤ 3 * Θ := max_le hb (by linarith)
    rw [hL, e]
    linarith
  refine ⟨⌈Real.exp L⌉₊, by exact_mod_cast h_log_height_nonneg_2, h_exp_eq_abs_norm.trans hQ, ?_, ?_, ?_⟩
  · linarith [le_max_left b 0]
  · linarith
  · linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.pairwise_approximation
