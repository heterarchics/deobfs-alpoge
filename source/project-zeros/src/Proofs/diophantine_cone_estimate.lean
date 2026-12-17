module
public import Proofs.sieve_approximation_estimate
public import Proofs.smul_scaling_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter
open spectral_character_approximation.rational_approximation_bounds

private theorem main_estimate_bound_cone_evaluation_bounds_2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (Q i) a) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q)
    (hB : uniform_random_variable B) (hΘ : 100 ≤ Θ) (h_transpose_eq : Θ ^ 40 ≤ sc.T) (h_m_le_theta : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ))
    (h_scaled_bound_8 : ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.approximation_sequence ((approximation_data_field_sieve_construction.smul ((5 * m : ℕ) : ℝ≥0)
        (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have theta_pow_le_g : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have h_sq_eq : ∀ α, uniform_random_variable (fun o => B o α) := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => B o α) hB
  obtain ⟨seq_bound_result, hS1, one_le_h, one_le_lambda, he1, l_ne_one⟩ := parameter_inequalities_rational_approximation_bounds_3 (K := ((1 : ℝ≥0) : ℝ)) hΘ h_transpose_eq h_ideal_gen_prop hN1 h_scaled_bound_8
    (by simp) (by simpa using h_defect_lower_bound)
  have hP := sum_bound_rational_approximation_bounds_3_2 (fun α : is_norm_on_R2 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω wronskian_valuation_bounds_2 he₀ seq_bound_result (fun α => (J α.2).mean _ (h_sq_eq α))
    (fun α => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w ((J α.2).approx _ (h_sq_eq α)) le_rfl le_rfl he) (one_le_lambda.trans hΛ)
  simp only [one_smul] at hP
  have lam_pow_bound := smul_scaling_rational_approximation_bounds_3 hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have scaled_lambda_le : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have point_map_eval : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ wronskian_valuation_bounds_2 h
  have hS0 : 0 ≤ 2 * (((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w lam_pow_bound ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := point_map_eval 3 10 (by norm_num)
  · have h_alg_indep_apply : 0 ≤ ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 one_le_h h_alg_indep_apply (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem main_bound_under_diophantine_approximation {galois_orbit_finiteness_2 : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.field_sieve_data sc (Q i) a)
    (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (hB : uniform_random_variable B)
    (hCf : ∀ (shifted_argument : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R₀), (∀ v, w.A.finite_step_range_condition (shifted_argument v)) →
      1 ≤ R₀ →
      w.d.D ((matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument R₀ hz).mk_step_function_data.support_pair ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (shifted_argument v) + galois_orbit_finiteness_2 * (R₀ : ℝ) ^ 2)
    (h_poly_ne_zero : 0 ≤ galois_orbit_finiteness_2) (degree_le_g : galois_orbit_finiteness_2 ≤ sc.G) (hΘ : 100 ≤ Θ) (h_transpose_eq : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (h_m_le_theta : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ))
    (h_scaled_bound_8 : ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (h_open_condition : sc.T ≤ ϖ) (decomposition_x : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_radius_bound_2 : (R : ℝ) ≤ sc.G ^ 4) :
    w.approximation_sequence ((scaled_combination_filter ϖ R fun v => filter_construction_from_bijective (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_min_spec : 0 < sc.G := by linarith
  have term_pfijol : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h_good_seq_bound, hS2, h_coeff_vanishes_2, rank_exp_bound, e2_intertwining, linear_le_tower⟩ := parameter_inequalities_rational_approximation_bounds_3 (K := ((m : ℝ≥0) : ℝ)) hΘ h_transpose_eq h_ideal_gen_prop hN1 h_scaled_bound_8
    (by simpa using hm1) (by simpa using h_m_le_theta)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := sum_bound_rational_approximation_bounds_3_3 (σ := is_norm_on_R2 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_good_seq_bound (rank_exp_bound.trans hΛ)
  have hinf := sum_bound_rational_approximation_bounds_3_3 (σ := is_norm_on_R2 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_good_seq_bound (rank_exp_bound.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set sum_product_decomposition_property : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with h_weights_transform
  set integral_closure_level_bounds : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with h_prime_2
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with base_result_concludes_main_package
  have apply_extension : ∀ v : option_int_type, matrix_word_data.shift_invariance_bounds (filter_construction_from_bijective (κ := κ) J v) sum_product_decomposition_property integral_closure_level_bounds op := by
    intro v
    cases v with
    | none => exact matrix_word_data.predicate_preserved_under_map (bijective_implies_surjective_on_fintype bijective_index_reversal) hinf
    | some b => exact matrix_word_data.predicate_preserved_under_map (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have h_poly_2 : 0 ≤ sum_product_decomposition_property := by positivity
  have h_deriv_3 : 0 ≤ integral_closure_level_bounds := by positivity
  have h_op_nonneg : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i)))
      (4 * sum_product_decomposition_property) (4 * integral_closure_level_bounds) (4 * op) := by
    intro i X hX
    have h := smul_scaling_rational_approximation_bounds_3 (apply_extension (example_values i) X hX) (mk_renaming_perm (example_values i))
    have h_aeval_eq_submodule : ((mk_renaming_perm (example_values i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mk_renaming_perm, example_values] <;> norm_num
    exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h (by gcongr) (by gcongr) (by gcongr)
  have h_base_height_ge_one : (1 : ℝ) ≤ ϖ := by linarith
  have deficiency_eq_one : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast h_base_height_ge_one
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have successor_case : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [base_result_concludes_main_package]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have analytic_approx : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have bound_expression_2 : (ϖ : ℝ) * (4 * sum_product_decomposition_property + 4 * op) + 4 ≤ R := by
    have h1 : 4 * sum_product_decomposition_property + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * sum_product_decomposition_property = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [h_weights_transform]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * sum_product_decomposition_property + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 h_varpi_ne_zero.le
    have e : (ϖ : ℝ) * (4 * sum_product_decomposition_property + 4 * op + 4) = ϖ * (4 * sum_product_decomposition_property + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨shifted_argument, hzI, h_approx_15, h_diff_det, -, h_separation_2⟩ := matrix_word_data.multi_point_approximation (k := 3) (by norm_num) fin3_embedding_injective deficiency_eq_one
    (R₀ := R) (z := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i))) hz bound_expression_2 B hB
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := h_separation_2 (1, 0) existence_special_eigenvector B hB
  have coeff_map_2 := smul_scaling_rational_approximation_bounds_3 hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le h_base_height_ge_one (by linarith)) decomposition_x
    exact_mod_cast this
  have last_component_7 := hCf shifted_argument R hzI h_approx_15 hR1
  have norm_bound_7 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w coeff_map_2 ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) h_base_height_ge_one
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) h_base_height_ge_one
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have bounded_height_and_index_main_implication : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    rw [norm_bound_7]
    linarith
  · have hsum : ∑ v, w.d.D (shifted_argument v) ≤ 3 * (ϖ * (4 * integral_closure_level_bounds)) := by
      rw [Fin.sum_univ_three]
      linarith [h_diff_det 0, h_diff_det 1, h_diff_det 2]
    have r_nonneg : (0 : ℝ) ≤ R := by positivity
    have valuation_compat : galois_orbit_finiteness_2 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have h_matrix_eq : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ r_nonneg h_radius_bound_2 2
          _ = sc.G ^ 8 := by ring
      calc galois_orbit_finiteness_2 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul degree_le_g h_matrix_eq (by positivity) h_min_spec.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument R hzI).mk_step_function_data.support_pair
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument R hzI).mk_step_function_data.support_pair
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [norm_bound_7]
      push_cast
      field_simp
    rw [e, div_le_iff₀ h_varpi_ne_zero]
    have a1 : (ϖ : ℝ) * (4 * integral_closure_level_bounds) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) h_varpi_ne_zero.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) h_base_height_ge_one
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have choice_2_aI1_n1_le_k0_2T : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have choice_a_n1_bound : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have bilinear_vanishing_main_implication : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have card_le_two_pow_T : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have a_le_t_minus_invR_times_J_with_Q : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 h_varpi_ne_zero.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have eval_rename_sum_inr_eq_aeval_map : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral h_open_condition
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
    rw [norm_bound_7]
    linarith

theorem existence_of_uniform_constant_cone_evaluation_bounds_2 : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.field_sieve_data sc (Q i) a) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q), uniform_random_variable B →
      w.approximation_sequence ((scaled_combination_filter ϖ R fun v => filter_construction_from_bijective (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.approximation_sequence ((approximation_data_field_sieve_construction.smul ((5 * m : ℕ) : ℝ≥0)
        (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨galois_orbit_finiteness_2, h_poly_ne_zero, hCf⟩ := exists_constant_D_bound
  refine ⟨40 + ⌈galois_orbit_finiteness_2⌉₊, ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_scaled_bound_le_threshold κ m hm h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x decomposition_x h_radius_bound_2 Q _ hQ log_p_le_bound a J B hB
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_transpose_eq : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_min_spec : 0 < sc.G := by linarith
  have theta_pow_le_g : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    linarith
  have degree_le_g : galois_orbit_finiteness_2 ≤ sc.G := by
    have h1 : galois_orbit_finiteness_2 ≤ ((40 + ⌈galois_orbit_finiteness_2⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil galois_orbit_finiteness_2]
    have h2 : ((40 + ⌈galois_orbit_finiteness_2⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈galois_orbit_finiteness_2⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈galois_orbit_finiteness_2⌉₊ < 100 ^ (40 + ⌈galois_orbit_finiteness_2⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈galois_orbit_finiteness_2⌉₊) ≤ Θ ^ (40 + ⌈galois_orbit_finiteness_2⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := h_infimum_bound_2.beta_T_bounds.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈galois_orbit_finiteness_2⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_infimum_bound_2.scale_bound
  have hcard : ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have h_scaled_bound_8 : ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_sq_eq : ∀ α, uniform_random_variable (fun o => B o α) := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => B o α) hB
  exact ⟨main_bound_under_diophantine_approximation J B hB (hCf w) h_poly_ne_zero degree_le_g hΘ h_transpose_eq hm h_m_le_theta hN1 h_scaled_bound_8 he hΛ h_open_condition decomposition_x h_radius_bound_2,
    main_estimate_bound_cone_evaluation_bounds_2 J B hB hΘ h_transpose_eq h_m_le_theta hN1 h_scaled_bound_8 he hΛ⟩

end spectral_character_approximation.Filter.approximation_bounds
