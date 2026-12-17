module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.measure_shift_bounds

theorem arithmetic_inequalities_for_parameters {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_indep_family_2 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT valuation_subring_integral.le
      _ = T ^ 2 := by ring
  have iterated_tower_bounds_2 : 10 ^ 4 ≤ T ^ 2 := by linarith
  have h_t_sq_le_t_cube : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg valuation_subring_integral.le 2)
      _ = T ^ 3 := by ring
  have implies_chain_step : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have field_descent_to_polynomial : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 (pow_nonneg valuation_subring_integral.le 3)
      _ = T ^ 5 := by ring
  have h_pow_ineq_6 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have height_eq_one_when_in_ring : 1 ≤ T ^ (a + 3) := one_le_pow₀ analytic_approx
  have height_of_finite_family_nonneg : 0 < T ^ (a + 3) := by linarith
  have h_aeval_ne_zero : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have one_le_pow_five : 1 ≤ T ^ 5 := one_le_pow₀ analytic_approx
  have implication_chain_2 : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg valuation_subring_integral.le 5) height_eq_one_when_in_ring) h_aeval_ne_zero
  have t_pow_le_g : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right height_of_finite_family_nonneg.le one_le_pow_five) h_aeval_ne_zero
  have h_pow_bound_30 : 8 * T ≤ T ^ 5 := by linarith
  have h_poly_bound_3 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left h_pow_bound_30 height_of_finite_family_nonneg.le
      _ ≤ G := h_aeval_ne_zero
  have h_min_spec : 0 < G := by linarith
  have h_exp_bound_11 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg valuation_bound_submodule_2 (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_exp_bound_11 h_min_spec.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with h_ratio_quantity_eq
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [h_ratio_quantity_eq, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) height_eq_one_when_in_ring
  have homogeneous_mul : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) height_of_finite_family_nonneg.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left h_poly_bound_3 h_min_spec.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have l_pos : 0 ≤ Real.log X := Real.log_nonneg hX1
  have sum_bound_delta_pow : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos valuation_subring_integral valuation_subring_integral) h_min_spec
    nlinarith
  have h_contradiction : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have drop_first_var_aeval := mul_le_mul h_contradiction hL l_pos sum_bound_delta_pow
    have ceiling_quotient_formula : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have degree_formula_local_embedding_approximation : 32000 * T ^ 2 ≤ G := by linarith
    have unit_shift_lemma : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have pair_four_eq_neg_2 : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation (pow_nonneg h_min_spec.le 3)
    have pair_five_eq_inv : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have ceiling_quotient_formula : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_min_spec.le
    have degree_formula_local_embedding_approximation : 2 ≤ G * G := by nlinarith
    have unit_shift_lemma : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left degree_formula_local_embedding_approximation (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg valuation_bound_submodule_2 h_min_spec.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) valuation_bound_submodule_2) hS0) l_pos)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_min_spec.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2 hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have a_le_t_minus_invR_times_J_with_Q : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ height_of_finite_family_nonneg.le t_pow_le_g 3
    have h_g_le_iterate : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg valuation_bound_submodule_2 3
    have two_pow_le_ack_three : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) h_min_spec.le
    have pow_four_le_two_pow : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg two_pow_le_ack_three (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 two_pow_le_ack_three) a_le_t_minus_invR_times_J_with_Q
            (pow_nonneg height_of_finite_family_nonneg.le 3) pow_four_le_two_pow
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right h_g_le_iterate (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos valuation_subring_integral a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos valuation_subring_integral 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem sqrt_bound_with_d_and_s {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have type_nonempty : T ≠ 0 := valuation_subring_integral.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos valuation_subring_integral a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ type_nonempty, mul_one]
  have i_two_ge_one : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ valuation_subring_integral (by norm_num)]
    norm_num
    linarith
  have index_type_d_lower_bound_one : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left index_type_d_lower_bound_one hs0.le, mul_le_mul_of_nonneg_left i_two_ge_one hs0.le]

end spectral_character_approximation.global_zeta_properties.measure_shift_bounds
