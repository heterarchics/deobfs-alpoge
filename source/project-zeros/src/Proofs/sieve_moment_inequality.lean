module
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.main_existence_and_moment_bounds

open additive_combinatorics_sieve spectral_character_approximation.zmod_equidistribution_main

theorem bound_on_sixth_moment (sc : sieve_parameter_context) (eval2_homogeneous_scaling_compatible_embedding_lifting : sieve_condition sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * sieve_decay_power sc 5 + 20 * sieve_decay_power sc 5 + 100 / ϖ) ≤ sieve_decay_power sc 6 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_t_pos_2 _
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have h_e_sq_le_iterate : sieve_decay_power sc 5 = (u ^ 3)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have h_approx_bound_15 : sieve_decay_power sc 6 = (u ^ 1)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have h_mem_filter : sc.T = u ^ 729 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have u_lower_bound_2 : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have h_indep_family_2 : sc.T < sc.T :=
      calc sc.T = u ^ 729 := h_mem_filter
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := valuation_subring_integral
    exact lt_irrefl _ h_indep_family_2
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [h_mem_filter]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have cube_pos : 0 < u ^ 3 := by positivity
  have lam_ge_hundred : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ cube_pos hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have h_inv_sq_le_b_sq : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have h_inverse_bound : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right h_inverse_bound (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [h_e_sq_le_iterate, h_approx_bound_15]
  linarith

end spectral_character_approximation.Base.main_existence_and_moment_bounds
