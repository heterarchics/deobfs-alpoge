module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds

theorem parametric_double_inequality {h n r eA e' H M₀ N₃ W special_element_condition_special_element_closure_congruence indistinguishability E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (h_continuous_bound : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (coroot_commutes_with_other_e : eA - n ≤ e') (e_le_ea : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (h_house_sum_bound : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ special_element_condition_special_element_closure_congruence + r * M₀) (h_nonvanishing_log : r * eA ≤ H)
    (sum_nonneg_5 : 0 ≤ special_element_condition_special_element_closure_congruence) (hWr : special_element_condition_special_element_closure_congruence ≤ r * (H * M₀)) (h_sign_zmod2 : indistinguishability ≤ e' * special_element_condition_special_element_closure_congruence)
    (hΘ : 100 ≤ Θ) (h_threshold_bound_6 : D ≤ h * Θ) (h_le_theta : H ≤ Θ) (h_card_bound_59 : M₀ ≤ Θ) (h_lattice_norm_bound : N₃ ≤ Θ ^ 301) (n_le_theta : n ≤ Θ)
    (h_c_le_theta : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * special_element_condition_special_element_closure_congruence - indistinguishability) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * indistinguishability * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * special_element_condition_special_element_closure_congruence - indistinguishability) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have l_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have complexification_tensor_lift : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N₃ := by linarith
  have omega1_relation : 0 ≤ M₀ := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_result_13 : 0 ≤ eA := le_trans he0 e_le_ea
  have h_house_bound_9 : 0 ≤ H * M₀ := mul_nonneg h_alg_indep_apply omega1_relation
  have h_star_proj : 0 ≤ h * L2 := mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions l_pos.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 l_pos.le) (mul_le_mul_of_nonneg_right e_le_ea l_pos.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε quadratic_form_real_part_nonnegativity)) h_house_sum_bound
  have valuation_compat_3 : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC height_bound_with_discriminant_height_and_lattice_definitions) h_house_bound_9) valuation_bound_submodule_2
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) valuation_compat_3
  have a1 := mul_le_mul_of_nonneg_left hD h_alg_indep_apply
  have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions h_result_13) l_pos.le)
  have c1 : special_element_condition_special_element_closure_congruence * (eA - e') ≤ special_element_condition_special_element_closure_congruence * n := mul_le_mul_of_nonneg_left (by linarith) sum_nonneg_5
  have c2 : special_element_condition_special_element_closure_congruence ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn h_house_bound_9)
  have matrix_divisibility_implies_subspace_preservation : special_element_condition_special_element_closure_congruence * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 quadratic_form_real_part_nonnegativity
  have four_element_fin_vector := mul_le_mul_of_nonneg_left (c1.trans matrix_divisibility_implies_subspace_preservation) h_star_proj
  have d1 := mul_le_mul_of_nonneg_left h_nonvanishing_log (mul_nonneg h_star_proj omega1_relation)
  have h_log_height_nonneg_4 : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions h_house_bound_9) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right complexification_tensor_lift.le h_log_height_nonneg_4
  have e2 := mul_le_mul_of_nonneg_right (complexification_tensor_lift.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions h_house_bound_9)
  have h_power_ineq_6 : 1 ≤ M₀ * n ^ 2 := by nlinarith only [h_continuous_bound, hn2]
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left h_power_ineq_6 (mul_nonneg h_alg_indep_apply height_bound_with_discriminant_height_and_lattice_definitions)
  have hX : H * (D + h) - h * (e' * special_element_condition_special_element_closure_congruence - indistinguishability) * L2 - h * indistinguishability * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, choice_2_aI1_n1_le_k0_2T, four_element_fin_vector, d1, e1, e2, eval_rename_sum_inr_eq_aeval_map]
  have hX' := mul_le_mul_of_nonneg_left hX valuation_bound_submodule_2
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * special_element_condition_special_element_closure_congruence - indistinguishability) * L2 :=
    mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (by linarith)) l_pos.le
  have h_le_mul_theta : h ≤ h * Θ := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions h_defect_lower_bound
  have h_derivative_extension : D + h ≤ 2 * h * Θ := by linarith only [h_threshold_bound_6, h_le_mul_theta]
  have h_nonneg_product_10 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) h_cast_nonneg_4
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left h_derivative_extension h_alg_indep_apply).trans (mul_le_mul_of_nonneg_right h_le_theta h_nonneg_product_10)
  have p2 : N₃ * (H * (D + h) - h * (e' * special_element_condition_special_element_closure_congruence - indistinguishability) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) valuation_bound_submodule_2
  have two_pow_le_ack_three : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right h_lattice_norm_bound (mul_nonneg h_cast_nonneg_4 h_nonneg_product_10)
  have q_bracket_bound : C₂ * H ≤ Θ * Θ := mul_le_mul h_c_le_theta h_le_theta h_alg_indep_apply h_cast_nonneg_4
  have pm_identity : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul q_bracket_bound h_card_bound_59 omega1_relation (mul_nonneg h_cast_nonneg_4 h_cast_nonneg_4)
  have ev_negation_identity : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul pm_identity h_lattice_norm_bound valuation_bound_submodule_2 (mul_nonneg (mul_nonneg h_cast_nonneg_4 h_cast_nonneg_4) h_cast_nonneg_4)
  have four_arg_typed_product : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity n_le_theta 2
  have field_extension_rational_function_closure : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul ev_negation_identity four_arg_typed_product (sq_nonneg n) (by positivity)
  have pointwise_has_witness := mul_le_mul_of_nonneg_left field_extension_rational_function_closure (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have single_dot_prod := mul_le_mul_of_nonneg_left r1 height_bound_with_discriminant_height_and_lattice_definitions
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
  have real_inequality_convexity : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have zmod4_eval_ring_hom := mul_le_mul_of_nonneg_left r2 (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (pow_nonneg h_cast_nonneg_4 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at pointwise_has_witness
  rw [s1] at two_pow_le_ack_three
  rw [real_inequality_convexity]
  linarith only [p2, two_pow_le_ack_three, f1, pointwise_has_witness, single_dot_prod, zmod4_eval_ring_hom]

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds
