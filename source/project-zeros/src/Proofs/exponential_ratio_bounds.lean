module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.exponential_inequality_estimates

theorem exp_neg_eta_bounds {η combined_structural_conditions_analytic_coordinate_subalgebra : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 50) (h_eta_support : η⁻¹ ≤ combined_structural_conditions_analytic_coordinate_subalgebra) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra * (1 - Real.exp (-η)) := by
  have e2_intertwining : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h_ratio_bound_6 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have h_component_weight_3 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h_component_weight_3 h_cc_nonzero.le
  have h_deriv_nonzero : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have h_one_le_prod : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra * η := by
    have := mul_le_mul_of_nonneg_right h_eta_support h_cc_nonzero.le
    rwa [inv_mul_cancel₀ h_cc_nonzero.ne'] at this
  have h_combined_cond_nonneg : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra := le_trans (inv_pos.mpr h_cc_nonzero).le h_eta_support
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h_deriv_nonzero h_combined_cond_nonneg
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) h_cc_nonzero], by linarith⟩

theorem le_of_sq_le_and_one_le {x Z : ℝ} (hx : 0 ≤ x) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem composite_ratio_bounds {β scaled_power_matrix combined_structural_conditions_analytic_coordinate_subalgebra k Or X U w : ℝ} (hβ : 0 < β) (h_key_result_3 : β ≤ scaled_power_matrix) (h_combined_conditions : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hk : 0 ≤ k)
    (hU : 0 < U) (j_inv_cubed_eq : w ^ 8 = U) (h_log_height_nonneg_4 : 0 ≤ X) (h_det_unit : X ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * U)
    (hOr : Or = k * scaled_power_matrix * X) :
    0 ≤ Or / (k * scaled_power_matrix) ∧ Or / (k * scaled_power_matrix) ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * U ∧
      0 ≤ β * Or / (k * scaled_power_matrix ^ 2) ∧ β * Or / (k * scaled_power_matrix ^ 2) ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * U ∧
      0 ≤ √(2 * Or / k) / scaled_power_matrix ∧ √(2 * Or / k) / scaled_power_matrix ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra * w ^ 4 := by
  have h_sup_nonneg : 0 < scaled_power_matrix := by linarith
  have h_combined_cond_nonneg : 0 < combined_structural_conditions_analytic_coordinate_subalgebra := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have transition_matrix_existence : k ≠ 0 := hkp.ne'
    have h_kronecker_delta_eq_one : scaled_power_matrix ≠ 0 := h_sup_nonneg.ne'
    have q_bracket_bound : Or / (k * scaled_power_matrix) = X := by rw [hOr]; field_simp
    have pm_identity : β * Or / (k * scaled_power_matrix ^ 2) = β * X / scaled_power_matrix := by rw [hOr]; field_simp
    have ev_negation_identity : 2 * Or / k = 2 * scaled_power_matrix * X := by rw [hOr]; field_simp
    rw [q_bracket_bound, pm_identity, ev_negation_identity]
    refine ⟨h_log_height_nonneg_4, h_det_unit, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ h_sup_nonneg]
      have h1 := mul_le_mul_of_nonneg_left h_key_result_3 h_log_height_nonneg_4
      have h2 := mul_le_mul_of_nonneg_right h_det_unit h_sup_nonneg.le
      linarith
    · rw [div_le_iff₀ h_sup_nonneg, Real.sqrt_le_left (by positivity)]
      have e : (2 * combined_structural_conditions_analytic_coordinate_subalgebra * w ^ 4 * scaled_power_matrix) ^ 2 = 4 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * scaled_power_matrix ^ 2 * U := by rw [← j_inv_cubed_eq]; ring
      rw [e]
      have h1 : β * combined_structural_conditions_analytic_coordinate_subalgebra * U ≤ scaled_power_matrix * combined_structural_conditions_analytic_coordinate_subalgebra * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_key_result_3 h_combined_cond_nonneg.le) hU.le
      have h2 : combined_structural_conditions_analytic_coordinate_subalgebra ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ scaled_power_matrix ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (h_det_unit.trans h1) (by positivity : (0 : ℝ) ≤ 2 * scaled_power_matrix)
      have h5 : 0 ≤ scaled_power_matrix ^ 2 * U * combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 := by positivity
      linarith

theorem large_expression_upper_bound {β combined_structural_conditions_analytic_coordinate_subalgebra s lattice_height_bound w t polynomial_growth_closure rho_val lo ny h_finite_place_log epsilon_param_3 ε eigenvalue_condition_pullback homogeneous_valuation_norm_bounds algebra_tower_analytic_eval : ℝ}
    (hβ : 0 < β) (h_combined_conditions : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hs0 : 0 < s) (hθ₀ : 0 ≤ lattice_height_bound) (extension_defect : lattice_height_bound + s < 1)
    (hw0 : 0 ≤ w) (huw : lattice_height_bound + s ≤ w ^ 4) (h_lift_decomposition : w ^ 4 ≤ w ^ 2) (exists_lift_with_decomposition : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (beta_upper_bound_2 : β ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra * ε) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra)
    (hPb : polynomial_growth_closure ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3) (h_bound_59 : rho_val ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3)
    (hlo : rho_val * lo ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra) (norm_nonneg_shifted : 0 ≤ ny) (hny : ny ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (h_choose_second : 0 ≤ h_finite_place_log) (log_lead_exists : h_finite_place_log ≤ combined_structural_conditions_analytic_coordinate_subalgebra)
    (h_norm_pos_2 : epsilon_param_3 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra) (h_tuple_decomp : 0 ≤ eigenvalue_condition_pullback) (destructured_component : eigenvalue_condition_pullback ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * (lattice_height_bound + s))
    (h_one_le_pow_8 : homogeneous_valuation_norm_bounds ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * (lattice_height_bound + s)) (h_obtain_result_5 : 0 ≤ algebra_tower_analytic_eval) (last_component_4 : algebra_tower_analytic_eval ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra * w ^ 4) :
    t * lattice_height_bound + polynomial_growth_closure * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * h_finite_place_log + ε * ny) +
        epsilon_param_3 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (rho_val * (lo * lattice_height_bound + 20 * β * s ^ 20 + eigenvalue_condition_pullback) + β * (ny + 1) * s ^ 8 + homogeneous_valuation_norm_bounds +
            t * h_finite_place_log * (4 * s ^ 9 + algebra_tower_analytic_eval))) ≤
      ε * (100 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * w) := by
  have h_combined_cond_nonneg : 0 < combined_structural_conditions_analytic_coordinate_subalgebra := by linarith
  have hs1 : s ≤ 1 := by linarith
  have transcendence_basis_implies_intermediate_field_generation : s ≤ lattice_height_bound + s := by linarith
  have h_le_add_s : lattice_height_bound ≤ lattice_height_bound + s := by linarith
  have house_pow_le_pow_house : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ lattice_height_bound + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans transcendence_basis_implies_intermediate_field_generation
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ m n : ℕ, m ≤ n → combined_structural_conditions_analytic_coordinate_subalgebra ^ m ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ n := fun m n h => pow_le_pow_right₀ h_combined_conditions h
  have h_bound_56 : 0 ≤ β * (lattice_height_bound + s) := by positivity
  have h_u_first : lattice_height_bound + s ≤ w := huw.trans (h_lift_decomposition.trans exists_lift_with_decomposition)
  have choice_2_aI1_n1_le_k0_2T : t * lattice_height_bound ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * ε * (lattice_height_bound + s) := by
    have a := mul_le_mul ht h_le_add_s hθ₀ (by positivity : 0 ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra)
    have b := mul_le_mul_of_nonneg_right beta_upper_bound_2 (by positivity : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra * (lattice_height_bound + s))
    linarith
  have succ_above_eq : 20 * β * s ^ 20 ≤ 20 * β * (lattice_height_bound + s) :=
    mul_le_mul_of_nonneg_left (house_pow_le_pow_house 20 (by norm_num)) (by positivity)
  have choice_a_n1_bound : polynomial_growth_closure * (20 * β * s ^ 20) ≤ 40 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * ε * (lattice_height_bound + s) := by
    have b := mul_le_mul hPb succ_above_eq (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right beta_upper_bound_2 (by positivity : 0 ≤ 20 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * (lattice_height_bound + s))
    linarith
  have h_t_bound : t * h_finite_place_log ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * ε := by
    have a := mul_le_mul ht log_lead_exists h_choose_second (by positivity)
    have b := mul_le_mul_of_nonneg_right beta_upper_bound_2 (by positivity : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra * combined_structural_conditions_analytic_coordinate_subalgebra)
    linarith
  have card_le_two_pow_T : 4 * s ^ 9 * (t * h_finite_place_log + ε * ny) ≤ 12 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * ε * (lattice_height_bound + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds 1 3 (by norm_num)) hε0.le
    have e : t * h_finite_place_log + ε * ny ≤ 3 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (lattice_height_bound + s) by linarith [house_pow_le_pow_house 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have tau_f_in_valuation_ring : rho_val * (lo * lattice_height_bound + 20 * β * s ^ 20 + eigenvalue_condition_pullback) + β * (ny + 1) * s ^ 8 + homogeneous_valuation_norm_bounds ≤
      50 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo h_le_add_s hθ₀ (by positivity : 0 ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra)
    have a2 := mul_le_mul h_bound_59 succ_above_eq (by positivity) (by positivity)
    have a3 := mul_le_mul h_bound_59 destructured_component h_tuple_decomp (by positivity)
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra + 1) hβ.le)
      (house_pow_le_pow_house 8 (by norm_num)) (by positivity) (by positivity)
    have derivation_pair_in_closure := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 1 4 (by norm_num)) h_bound_56
    have power_p_minus_one_in_closure := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 3 4 (by norm_num)) h_bound_56
    have z0 := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 0 4 (by norm_num)) h_bound_56
    have linear_bound_sq : rho_val * (lo * lattice_height_bound + 20 * β * s ^ 20 + eigenvalue_condition_pullback) + β * (ny + 1) * s ^ 8 + homogeneous_valuation_norm_bounds ≤
        25 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * (β * (lattice_height_bound + s)) := by simp only [pow_zero, pow_one] at z0 derivation_pair_in_closure; linarith
    have c := mul_le_mul_of_nonneg_right beta_upper_bound_2 (by positivity : 0 ≤ 25 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * (lattice_height_bound + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 5 * ε)
    linarith
  have real_inequality_convexity : t * h_finite_place_log * (4 * s ^ 9 + algebra_tower_analytic_eval) ≤ 12 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + algebra_tower_analytic_eval ≤ 6 * combined_structural_conditions_analytic_coordinate_subalgebra * w ^ 4 := by
      have := house_pow_le_pow_house 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right h_combined_conditions (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul h_t_bound a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * combined_structural_conditions_analytic_coordinate_subalgebra * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra + 1) (house_pow_le_pow_house 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right h_combined_conditions (by positivity : 0 ≤ lattice_height_bound + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (rho_val * (lo * lattice_height_bound + 20 * β * s ^ 20 + eigenvalue_condition_pullback) + β * (ny + 1) * s ^ 8 + homogeneous_valuation_norm_bounds +
        t * h_finite_place_log * (4 * s ^ 9 + algebra_tower_analytic_eval)) ≤ (12 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add tau_f_in_valuation_ring real_inequality_convexity) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have derivation_pair_in_closure := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 1 6 (by norm_num)) p
    have four_vector_interleave := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 4 6 (by norm_num)) p
    have convexity_bound := mul_le_mul_of_nonneg_right (one_point_weighted_sum_probabilistic_independence_bounds 5 6 (by norm_num)) p
    have value_preservation : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at derivation_pair_in_closure
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (rho_val * (lo * lattice_height_bound + 20 * β * s ^ 20 + eigenvalue_condition_pullback) + β * (ny + 1) * s ^ 8 + homogeneous_valuation_norm_bounds +
        t * h_finite_place_log * (4 * s ^ 9 + algebra_tower_analytic_eval))) ≤ 12 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have choice_complex_product_le := mul_le_mul h_norm_pos_2 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (lattice_height_bound + s) ≤ ε * w := mul_le_mul_of_nonneg_left h_u_first hε0.le
  have pm_identity : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left exists_lift_with_decomposition hε0.le
  have p2 : 0 ≤ ε * (lattice_height_bound + s) := by positivity
  have two_pow_le_ack_three : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (one_point_weighted_sum_probabilistic_independence_bounds 2 6 (by norm_num)) q p2 (by positivity)
  have matrix_divisibility_implies_subspace_preservation := mul_le_mul (one_point_weighted_sum_probabilistic_independence_bounds 3 6 (by norm_num)) q p2 (by positivity)
  have four_element_fin_vector := mul_le_mul (one_point_weighted_sum_probabilistic_independence_bounds 4 6 (by norm_num)) q p2 (by positivity)
  have linear_bound_coefficient := mul_le_mul (one_point_weighted_sum_probabilistic_independence_bounds 4 6 (by norm_num)) pm_identity two_pow_le_ack_three (by positivity)
  have hecke_Hv_satisfies_condition : 0 ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * (ε * w) := by positivity
  linarith

end spectral_character_approximation.lattice_approximation_and_height_bounds.exponential_inequality_estimates
