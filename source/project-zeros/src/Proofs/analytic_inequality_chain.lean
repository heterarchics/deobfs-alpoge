module
public import Proofs.nested_bound_construction
public import Proofs.rpow_ceil_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

theorem main_inequality_chain_construction_threshold_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_threshold_4 : ℕ, ∀ mk_renaming_perm : ℕ, h_threshold_4 ≤ mk_renaming_perm → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side →
    ∀ (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
    derived_quantities C cp A₁ a x η n m side galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param →
    ∀ (T h Y E ρ o ε U δ : ℝ), auxiliary_constraints mk_renaming_perm B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1) ≤ galois_orbit_finiteness_2 * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun mk_renaming_perm h_aeval_eq_submodule B => ?_⟩
  by_cases h_threshold_pos : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.theta_pos_4 h_threshold_pos
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hxF⟩ := construction_combined_bounds C cp ϑ A₁ a
  obtain ⟨shifted_weierstrass_p_weierstrass_curve_parametrization, hxL⟩ := log_poly_dominated_by_power 4 ϑ h_threshold_pos
  refine ⟨|j_invariant_formula_sigma_embedding_derivations| + |shifted_weierstrass_p_weierstrass_curve_parametrization| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  have h_exists_f : j_invariant_formula_sigma_embedding_derivations ≤ x := by linarith [le_abs_self j_invariant_formula_sigma_embedding_derivations, abs_nonneg shifted_weierstrass_p_weierstrass_curve_parametrization, abs_nonneg j_invariant_formula_sigma_embedding_derivations]
  have h_le_x : shifted_weierstrass_p_weierstrass_curve_parametrization ≤ x := by linarith [le_abs_self shifted_weierstrass_p_weierstrass_curve_parametrization, abs_nonneg shifted_weierstrass_p_weierstrass_curve_parametrization, abs_nonneg j_invariant_formula_sigma_embedding_derivations]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg shifted_weierstrass_p_weierstrass_curve_parametrization, abs_nonneg j_invariant_formula_sigma_embedding_derivations]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, depth_bound_hypothesis, hn1, radius_bound_2, -, h_m_le_n_3, hc_quotient, -⟩ :=
    hxF x h_exists_f η n m L side H0 galois_orbit_finiteness_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ hp_decomp h_witness_76 subgroup_exists real_param W
  obtain ⟨h_minkowski_approx, -, -⟩ := hxL x h_le_x
  have hx1 : 1 ≤ x := H0.h_x_at_least_one
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have spectrum_map_comp : 1 ≤ C := H0.c_lower_bound_3
  have hcp : 0 < cp := H0.cp_pos
  have analytic_approx : 1 ≤ T := (one_le_pow₀ hx1).trans good_set_abc_polynomial_construction.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have h_aeval_eq_submodule : (3000 : ℝ) ≤ mk_renaming_perm := by exact_mod_cast h_aeval_eq_submodule
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := rpow_exponent_bound (k := 1) (s := 1 / 2000) good_set_abc_polynomial_construction.sc_T_lower_bound hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with h_u_exists_2
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_log_abs_norm : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [h_u_exists_2, Real.log_rpow valuation_subring_integral]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_log_nonneg_30 : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have coefficients_realizable_as_mvpolynomials : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left linear_le_tower hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left linear_le_tower he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul hc_quotient hnx quadratic_form_real_part_nonnegativity hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul hc_quotient (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := rpow_exponent_bound (k := 3) (s := 1 / 1000) good_set_abc_polynomial_construction.sc_T_lower_bound hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have cubic_upper_bound : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have log_norm_sub_log_two : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left h_log_abs_norm; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := good_set_abc_polynomial_construction.U_at_least_100
  have hc_le_n : 0 ≤ C * n := by positivity
  have cramer_rule_det : 0 ≤ C * r := by positivity
  have group_action_jet_smoothness : 0 ≤ side * Real.log 2 := by positivity
  have slope_eq_lambda : 0 ≤ eq' * Real.log 2 := by positivity
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : 0 ≤ c * Real.log T := by positivity
  have height_of_finite_family_nonneg : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have n1_bound : (1 : ℝ) ≤ n := by
    have h := H0.h_threshold_8
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 h_threshold_pos.le
    linarith
  have hε := good_set_abc_polynomial_construction.epsilon_upper_bound_one_over_hundred
  have h_house_sum_bound : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg quadratic_form_real_part_nonnegativity, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have rank_subset_le : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left linear_le_tower hs0
    linarith [H0.distance_between_paths_sharing_a_bit_at_most_four]
  have norm_nonneg_z : 0 ≤ side * Real.log 2 := group_action_jet_smoothness
  have hε0 := good_set_abc_polynomial_construction.epsilon_nonneg
  have log_height_bound_9 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.h_threshold_8]
  have epsilon_zero_outside : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ norm_nonneg_z hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul h_house_sum_bound (mul_le_mul_of_nonneg_left log_height_bound_9 quadratic_form_real_part_nonnegativity) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set valuation_and_derivative_properties : ℝ := E + n ^ 2 with h_tendsto_3
  have h_e_eq_zero := good_set_abc_polynomial_construction.h_energy_nonneg
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ n1_bound
  have implies_sum_bounds : 1 ≤ valuation_and_derivative_properties := by linarith
  have zero_character_bounded_denominator : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have opaque_X_property_from_group_data : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * valuation_and_derivative_properties := by linarith
  have h_analytic_closure : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * valuation_and_derivative_properties := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * valuation_and_derivative_properties) := mul_le_mul h_m_le_n_3 opaque_X_property_from_group_data h_analytic_closure (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * valuation_and_derivative_properties)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * valuation_and_derivative_properties)) = P * valuation_and_derivative_properties := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * valuation_and_derivative_properties := h2.trans h3.le
  have n_sq_le_weight : (n : ℝ) ^ 2 ≤ valuation_and_derivative_properties := by linarith
  have h_n_plus_one_x_lt_one : ∀ X K : ℝ, X ≤ K * valuation_and_derivative_properties → C_times_X_plus_n2 C n X ≤ C * (K + 1) * valuation_and_derivative_properties := by
    intro X K hX
    unfold C_times_X_plus_n2
    have : X + n ^ 2 ≤ (K + 1) * valuation_and_derivative_properties := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * valuation_and_derivative_properties) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * valuation_and_derivative_properties := by ring
  have hA1 := h_n_plus_one_x_lt_one _ _ hX1
  have hA2 := h_n_plus_one_x_lt_one _ _ hA1
  have hfin : C * (C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * valuation_and_derivative_properties := by
    have : C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * valuation_and_derivative_properties := by linarith
    calc C * (C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * valuation_and_derivative_properties) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * valuation_and_derivative_properties := by ring
  have h_deg : C * (C * (C * (P + 1) + 1) + 1) ≤ galois_orbit_finiteness_2 := by
    rw [W.poly_degree_eq]
    unfold polynomial_logarithmic_cost_expression
    have h_c_sq_bound : (0 : ℝ) ≤ four_element_fin_vector C := Nat.cast_nonneg _
    have valuation_bound_6 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ spectrum_map_comp (by norm_num)
    have implication_chain : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ spectrum_map_comp (by norm_num)
    have nonarch_absval_prop : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ spectrum_map_comp (show 1 ≤ 4 by norm_num)
      simpa using this
    have exp_nilpotent_intertiner : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have inv_cp_nonneg : 0 ≤ 1 / cp := by positivity
    have h_eisenstein_ne_zero : 0 ≤ C ^ 4 := by positivity
    have h_nonneg_product_34 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [exp_nilpotent_intertiner]
    linarith
  calc C * (C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * valuation_and_derivative_properties := hfin
    _ ≤ galois_orbit_finiteness_2 * valuation_and_derivative_properties := mul_le_mul_of_nonneg_right h_deg (by linarith)

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
