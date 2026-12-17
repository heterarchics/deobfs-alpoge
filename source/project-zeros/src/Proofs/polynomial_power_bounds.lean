module

public import Proofs.predicate_height_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.polynomial_power_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem cubic_polynomial_bound_polynomial_power_bounds {Θ algebraic_height_bounds_3 m κ lam_eq lambda_param : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ algebraic_height_bounds_3) (h_elem_bound : algebraic_height_bounds_3 + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (h_m_le_theta : m ≤ Θ) (h_kappa_ge_one : 1 ≤ κ) (kappa_le_theta : κ ≤ Θ) (h_lambda_nonneg : 0 ≤ lam_eq) (h_mem_cast : lam_eq ≤ Θ) (h_last_bound_3 : 0 ≤ lambda_param)
    (hl : lambda_param ≤ Θ ^ 2) : κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * lambda_param) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_analytic_closure : 0 ≤ lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * lambda_param := by positivity
  have h1 : (algebraic_height_bounds_3 + 2) * m ≤ Θ * Θ := mul_le_mul h_elem_bound h_m_le_theta (by linarith) (by linarith)
  have h2 : (algebraic_height_bounds_3 + 2) * lambda_param ≤ Θ * Θ ^ 2 := mul_le_mul h_elem_bound hl h_last_bound_3 (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have opaque_X_property_from_group_data : lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * lambda_param ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul kappa_le_theta (by linarith) (by linarith) (by linarith)
  have reduction_coordinate_height_dichotomy : κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * lambda_param) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 opaque_X_property_from_group_data h_analytic_closure (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_defect_lower_bound
  have z_sub_x_ne_zero : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have eval_rename_sum_inr_eq_aeval_map : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem beta_T_bounds {T h : ℝ} (hT : 10 ^ 10 ≤ T) (height_product_bound : T ≤ h) (hw : ∃ ω : prime_weight_structure, (h * T) ^ 1260 ≤ ω.Λ) :
    parameter_constraints_predicate_height_bounds ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := by linarith
  have h_mem_t : T * T ≤ h * T := mul_le_mul_of_nonneg_right height_product_bound valuation_subring_integral.le
  have h_indep_family_2 : T ≤ T * T := le_mul_of_one_le_left valuation_subring_integral.le analytic_approx
  have one_le_ht : (1 : ℝ) ≤ h * T := by linarith
  have iterated_tower_bounds_2 : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ one_le_ht (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans h_indep_family_2 h_mem_t) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ one_le_ht (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ analytic_approx (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) h_mem_t 9
    linarith
  · rw [one_div]; exact inv_anti₀ valuation_subring_integral (by rw [sq]; exact h_indep_family_2)
  · exact inv_le_one_of_one_le₀ analytic_approx
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem scaled_power_inequality_polynomial_power_bounds {T h : ℝ} (hT : 10 ^ 10 ≤ T) (height_product_bound : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have z_sub_x_ne_zero : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) height_product_bound 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left z_sub_x_ne_zero height_bound_with_discriminant_height_and_lattice_definitions
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem product_bound_theta_seventh {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (h_sigma_exists : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (l_pos : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ h_sigma_exists (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem sum_square_bound_polynomial_power_bounds {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem linear_combination_bound_R {ϖ monic_poly_invertibility_envelope label_set Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (h_nonneg_ratio_3 : 0 ≤ monic_poly_invertibility_envelope) (h_witness_12 : monic_poly_invertibility_envelope ≤ Θ ^ 7) (h_o_nonneg_2 : 0 ≤ label_set)
    (h_intro_var_24 : label_set ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * monic_poly_invertibility_envelope + 4 * label_set + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_pow_le_one_3 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * monic_poly_invertibility_envelope + 4 * label_set + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * monic_poly_invertibility_envelope + 4 * label_set + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * monic_poly_invertibility_envelope + 4 * label_set + 6) = ϖ * (4 * monic_poly_invertibility_envelope + 4 * label_set + 2) + 4 * ϖ := by ring
  linarith

theorem quadratic_bound_T {T bound_var monic_poly_invertibility_envelope label_set Θ : ℝ} (hT : 100 ≤ T) (theta_pow_bound : bound_var ≤ T) (h_witness_12 : monic_poly_invertibility_envelope ≤ Θ ^ 7) (h_intro_var_24 : label_set ≤ 1)
    (h_theta_ge_eight : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : bound_var + 4 * monic_poly_invertibility_envelope + 4 * label_set + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem weighted_sum_bound_S {orbit_closure_and_subspace_codimension h_structure V respects_quadratic_scaling matrix_valuation_subring T h S : ℝ} (le_ceil_bound : 0 ≤ orbit_closure_and_subspace_codimension) (h_aux_le_sc : orbit_closure_and_subspace_codimension ≤ T) (hDz : h_structure ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (radius_bound : respects_quadratic_scaling ≤ T ^ 2) (c6_norm_bound : matrix_valuation_subring ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * h_structure + V + respects_quadratic_scaling + matrix_valuation_subring) (hS : 10 * (h * T ^ 16) ≤ S) : orbit_closure_and_subspace_codimension * (10 * h_structure + V + respects_quadratic_scaling + matrix_valuation_subring) ≤ S := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have opaque_X_property_from_group_data : 10 * h_structure + V + respects_quadratic_scaling + matrix_valuation_subring ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : orbit_closure_and_subspace_codimension * (10 * h_structure + V + respects_quadratic_scaling + matrix_valuation_subring) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul h_aux_le_sc opaque_X_property_from_group_data h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem log_sqrt_upper_bound {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (one_point_weighted_sum_probabilistic_independence_bounds : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_pow_le_one_3 : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have z_sub_x_ne_zero : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have h_sub_ne_zero : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left z_sub_x_ne_zero (by linarith)
  have eval_sum_result : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem mixed_bound_B_plus {h_structure orbit_closure_and_subspace_codimension A B respects_quadratic_scaling matrix_valuation_subring T theta_shifted_by_characteristic Θ : ℝ} (hDz : h_structure ≤ T ^ 14) (hP : orbit_closure_and_subspace_codimension * A ≤ B)
    (hX1 : orbit_closure_and_subspace_codimension * respects_quadratic_scaling ≤ Θ * T ^ 2) (hX2 : orbit_closure_and_subspace_codimension * matrix_valuation_subring ≤ Θ * T ^ 13) (c6_norm_bound : matrix_valuation_subring ≤ T ^ 13) (h_scaled_bound_le_threshold : Θ ≤ T)
    (hT : 100 ≤ T) (h_continuous_3 : T ^ 15 ≤ theta_shifted_by_characteristic) : 10 * h_structure + orbit_closure_and_subspace_codimension * (A + respects_quadratic_scaling + matrix_valuation_subring) + matrix_valuation_subring ≤ B + theta_shifted_by_characteristic := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have ackermann_bound_by_A : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : T * T ^ 14 = T ^ 15 := by ring
  have bounded_rational_projection_from_linear_map : orbit_closure_and_subspace_codimension * (A + respects_quadratic_scaling + matrix_valuation_subring) = orbit_closure_and_subspace_codimension * A + orbit_closure_and_subspace_codimension * respects_quadratic_scaling + orbit_closure_and_subspace_codimension * matrix_valuation_subring := by ring
  have iterate_ack_four_le_ack_six : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem sum_integral_inequality {Θ T orbit_closure_and_subspace_codimension galois_orbit_finiteness_2 m ϖ : ℝ} (hΘ : 100 ≤ Θ) (valuation_subring_integral : 0 < T) (h_scaled_bound_le_threshold : (Θ ^ 4) ^ 50 ≤ T) (le_ceil_bound : 0 ≤ orbit_closure_and_subspace_codimension)
    (h_unit_cofactor : orbit_closure_and_subspace_codimension ≤ Θ) (h_m_le_theta : m ≤ Θ) (h_c_nonneg : 0 ≤ galois_orbit_finiteness_2 * (m + 1)) (index_membership : galois_orbit_finiteness_2 * (m + 1) ≤ Θ * (2 * Θ))
    (h_varpi_ne_zero : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    orbit_closure_and_subspace_codimension * (galois_orbit_finiteness_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have inv_pos_bound : 0 < T⁻¹ := inv_pos.mpr valuation_subring_integral
  have inverse_bound : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_varpi_ne_zero valuation_subring_integral]; linarith
  have h_poly_coeff_nonneg : 0 ≤ galois_orbit_finiteness_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ galois_orbit_finiteness_2 * (m + 1) * T⁻¹ := mul_nonneg h_c_nonneg inv_pos_bound.le
    linarith
  have h_intro_var_24 : galois_orbit_finiteness_2 * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right index_membership inv_pos_bound.le
  have hA : galois_orbit_finiteness_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : orbit_closure_and_subspace_codimension * (galois_orbit_finiteness_2 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul h_unit_cofactor hA h_poly_coeff_nonneg (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) inv_pos_bound.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have choice_2_aI1_n1_le_k0_2T : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have choice_a_n1_bound : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 inv_pos_bound.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have analytic_approx : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h_scaled_bound_le_threshold (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right analytic_approx inv_pos_bound.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end spectral_character_approximation.Base.polynomial_power_bounds
