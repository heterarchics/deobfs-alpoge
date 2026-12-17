module
public import Proofs.uniform_constant_bound
public import Proofs.action_closeness_bounds
public import Proofs.sieve_decay_bounds
public import Proofs.free_lattice_independence
public import Proofs.combined_error_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem theorem_main_lattice_sieve_bound : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {κ m k N modulus_exponent_shifted q' : ℕ} [NeZero N] [NeZero modulus_exponent_shifted] [NeZero q']
      {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {finset_input : Finset (is_norm_on_R2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl uniform_zero_bound : ℕ} {δ : ℝ},
    main_hypothesis_bundle_main_sieve_estimate c sc g → zmod_equidistribution_main.sieve_condition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (lifted_eval 𝓔 N) →
    (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (lifted_eval finset_input modulus_exponent_shifted) → finset_input.Nonempty →
    (∀ x α, |(lifted_eval finset_input modulus_exponent_shifted x α : ℝ)| ≤ modulus_exponent_shifted * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ modulus_exponent_shifted →
    matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) →
    matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R) (matrix_word_data.perturbed_element_construction (5 * k : ℝ≥0) id (filter_refinement finset_input modulus_exponent_shifted ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc q' (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), (∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ β)) →
    Le (shift_modular (𝓔 := finset_input) (N₁ := q')) (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)
      (approximation_data_field_sieve_construction.smul (5 * k : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)) δ →
    Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := q')) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)))
      (C₁ * (δ + (m + 1) * zmod_equidistribution_main.sieve_decay_power sc 7)) := by
  obtain ⟨Co, house_one_le_one_house_function_and_theta_polynomials⟩ := pairing_pattern_structure.uniform_le_bound_with_constants
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N modulus_exponent_shifted q' _ _ _ 𝓔 finset_input ϖ R i₀ kl uniform_zero_bound δ parameter_constraints_main h_omega_tends_zero hε hκ h_m_le_theta kappa_le_theta hΘ h_c_le_theta h_third_3 hϖ
    h_extra_param theta_pow_bound hinj homogeneous_poly_eval_bound_galois_valuation_analytic_structure log_bound_26 h_pow_bound_35 h_scaled_bound_le_threshold from_membership final_assembly_result kernel_nonzero kernel_nonzero_2 h_close_point h_cast_left hq' infimum_related_value box_extension_bound hδ ζ hζ hle
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have lower_bound_t : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_omega_tends_zero.1)
  have spectrum_map_comp : 1 ≤ C := by omega
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast final_assembly_result.le
  have h_cf_mul_theta : (k : ℝ) ≤ Θ := hkm'.trans h_m_le_theta
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_min_invariant : (1 : ℝ) ≤ modulus_exponent_shifted := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus_exponent_shifted)
  have h_one_le_c : (1 : ℝ) ≤ C := by exact_mod_cast spectrum_map_comp
  have theta_power_bound_2 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) h_scaled_bound_le_threshold
  have last_arg : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := sieve_decay_power_bounds.power_inequality_from_1000th (by linarith) theta_power_bound_2
  have map_r_eq_s : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    sieve_decay_power_bounds.power_inequality_from_1000th (by positivity) (by rw [← pow_mul, mul_comm]; exact h_scaled_bound_le_threshold)
  have theta_sq_le : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) theta_power_bound_2
  have pow_le_pow_7 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_theta_pow_le_4 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
    exact (Real.log_le_log valuation_subring_integral (h_continuous_3.trans h_pow_bound_35)).trans log_bound_26
  have h_o_nonneg : 0 < zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_eq_image : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hlo : Real.log (zmod_equidistribution_main.sieve_decay_power sc 6)⁻¹ ≤ Θ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.log_inv, Real.log_rpow valuation_subring_integral]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
    linarith
  have frac_tail_sum_le : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_e_pow_le_poly : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := (Real.rpow_pos_of_pos valuation_subring_integral _).le
  have beta_in_t : sc.T ^ c ≤ g.β := parameter_constraints_main.2.2.2.1
  have h_varpi_ne_zero : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.beta_pos_x; positivity
  have h_open_condition : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4; positivity)
    have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
    have beta_ne_zero := g.beta_pos_x
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := h_continuous_3.trans (beta_in_t.trans (le_mul_of_one_le_right beta_ne_zero.le he))
    linarith
  have theta_pow_c_le_r_div_varpi : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ h_varpi_ne_zero, mul_comm]; exact h_extra_param
  have lam_ge_hundred : 100 / (ϖ : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ h_varpi_ne_zero valuation_subring_integral]; linarith
    exact h1.trans (sieve_decay_power_bounds.lower_bound_250_over_T sc lower_bound_t)
  have h_filter_times_t4_le_n : (modulus_exponent_shifted : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ h_one_le_c
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_kappa_ge_one (by exact_mod_cast from_membership))
    have h_theta : 1 ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
    calc (modulus_exponent_shifted : ℝ) ≤ modulus_exponent_shifted * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ modulus_exponent_shifted * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ modulus_exponent_shifted * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) h_theta
      _ ≤ N := h_cast_left
  have h_log_le_theta_4 : Real.log modulus_exponent_shifted ≤ Θ := (Real.log_le_log (by linarith) h_filter_times_t4_le_n).trans log_bound_26
  obtain ⟨h_extra_bound_4, log_upper_bound_2⟩ := sieve_decay_power_bounds.product_lower_bound_and_log_upper (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 log_bound_26
    spectrum_map_comp h_c_le_theta h_kappa_ge_one kappa_le_theta hm1 h_m_le_theta
  obtain ⟨h_product_lower, h_lower_bound_24⟩ := sieve_decay_power_bounds.product_lower_bound_and_log_upper (A := (modulus_exponent_shifted : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ h_min_invariant h_log_le_theta_4
    spectrum_map_comp h_c_le_theta h_kappa_ge_one kappa_le_theta from_membership h_cf_mul_theta
  have theta_plus_four_le : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_grid_option : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have h_card_le_m : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul kappa_le_theta (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_kappa_trans : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul kappa_le_theta (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_aeval_eq_submodule : ∀ v : option_int_type, ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [mk_renaming_perm]
  have h_log_le_theta_3 : Real.log (zmod_equidistribution_main.sieve_decay_power sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have h_p_adic_prop : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := sieve_decay_power_bounds.exists_close_point_with_property_v2 (w := w) hinj h_extra_bound_4 homogeneous_poly_eval_bound_galois_valuation_analytic_structure hΘ hm1 h_m_le_theta h_card_le_m log_upper_bound_2
      (δ := zmod_equidistribution_main.sieve_decay_power sc 6 / 4) (by positivity) (by linarith)
      (sieve_decay_power_bounds.log_inverse_bound_by_theta_squared h_o_nonneg (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨mk_renaming_perm v • u, (hu.smul (mk_renaming_perm v)).mono ?_, ?_⟩
    · calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_aeval_eq_submodule v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_theta_pow_le_4
        _ ≤ R / ϖ := theta_pow_c_le_r_div_varpi
    · change dist (mk_renaming_perm v • u) (mk_renaming_perm v • (make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y X) ≤ zmod_equidistribution_main.sieve_decay_power sc 6
      rw [normed_smul_metric_space.dist_smul_nnreal]
      calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * dist u ((make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y X) ≤ 4 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 4) :=
            mul_le_mul (h_aeval_eq_submodule v) hd dist_nonneg (by norm_num)
        _ = zmod_equidistribution_main.sieve_decay_power sc 6 := by ring
  have coeff_in_filter : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := sieve_decay_power_bounds.exists_close_point_with_property_v2 (w := w) kernel_nonzero h_product_lower h_close_point hΘ from_membership h_cf_mul_theta h_kappa_trans h_lower_bound_24
      (δ := zmod_equidistribution_main.sieve_decay_power sc 6 / 4) (by positivity) (by linarith)
      (sieve_decay_power_bounds.log_inverse_bound_by_theta_squared h_o_nonneg (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨mk_renaming_perm v • u, (hu.smul (mk_renaming_perm v)).mono ?_, ?_⟩
    · calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_aeval_eq_submodule v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_theta_pow_le_4
        _ ≤ R / ϖ := theta_pow_c_le_r_div_varpi
    · change dist (mk_renaming_perm v • u) (mk_renaming_perm v • (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X) ≤ zmod_equidistribution_main.sieve_decay_power sc 6
      rw [normed_smul_metric_space.dist_smul_nnreal]
      calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * dist u ((make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X) ≤ 4 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 4) :=
            mul_le_mul (h_aeval_eq_submodule v) hd dist_nonneg (by norm_num)
        _ = zmod_equidistribution_main.sieve_decay_power sc 6 := by ring
  have hρ : ∀ v : option_int_type, ((dimension_gap m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [dimension_gap, NNReal.coe_zero]; linarith
    | some a =>
      simp only [dimension_gap, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans h_m_le_theta
  have delta_sum_nonneg : 0 < zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ) := by positivity
  have h_sqrt_bound_10 : zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have log_inverse_bound : Real.log (zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    sieve_decay_power_bounds.log_inverse_bound_by_theta_squared h_o_nonneg (by linarith) hlo (by linarith) hΘ
  have h_card_iterated_bound : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))))
      (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := sieve_decay_power_bounds.exists_close_point_with_property_v2 (w := w) kernel_nonzero h_product_lower h_close_point hΘ from_membership h_cf_mul_theta h_kappa_trans h_lower_bound_24 delta_sum_nonneg h_sqrt_bound_10 log_inverse_bound v X hX
    obtain ⟨sum_problem_instance_parameters, hu₂, hd₂⟩ := sieve_decay_power_bounds.exists_close_point_with_property (w := w) kernel_nonzero h_product_lower h_close_point hΘ h_kappa_trans h_lower_bound_24 delta_sum_nonneg h_sqrt_bound_10 log_inverse_bound X hX
    refine ⟨mk_renaming_perm v • (u₁ ⊞₂ dimension_gap m k v • sum_problem_instance_parameters), ((hu₁.box (hu₂.smul (dimension_gap m k v))).smul (mk_renaming_perm v)).mono ?_, ?_⟩
    · have hr0 : ((dimension_gap m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have bilinear_vanishing_main_implication : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((dimension_gap m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (h_aeval_eq_submodule v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have eval_sum_result : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) eval_sum_result
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_theta_pow_le_4
        _ ≤ R / ϖ := theta_pow_c_le_r_div_varpi
    · have h_morphism_respects : dist sum_problem_instance_parameters (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ) := hd₂
      change dist (mk_renaming_perm v • (u₁ ⊞₂ dimension_gap m k v • sum_problem_instance_parameters))
        (mk_renaming_perm v • ((make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X ⊞₂ dimension_gap m k v • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)))
        ≤ zmod_equidistribution_main.sieve_decay_power sc 6
      rw [normed_smul_metric_space.dist_smul_nnreal]
      have hb := normed_smul_metric_space.op_lipschitz u₁ (dimension_gap m k v • sum_problem_instance_parameters) ((make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X)
        (dimension_gap m k v • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))
      rw [normed_smul_metric_space.dist_smul_nnreal] at hb
      have h_rho_cond : ((dimension_gap m k v : ℝ≥0) : ℝ) * dist sum_problem_instance_parameters (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤
          Θ * (zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ)) := mul_le_mul (hρ v) h_morphism_respects dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ dimension_gap m k v • sum_problem_instance_parameters)
          ((make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X ⊞₂ dimension_gap m k v • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤
          zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ) + Θ * (zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ)) := by linarith
      have e1 : zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ) + Θ * (zmod_equidistribution_main.sieve_decay_power sc 6 / (8 * Θ)) = zmod_equidistribution_main.sieve_decay_power sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ dimension_gap m k v • sum_problem_instance_parameters)
            ((make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted)).Y X ⊞₂ dimension_gap m k v • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))
          ≤ 4 * (zmod_equidistribution_main.sieve_decay_power sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (h_aeval_eq_submodule v) (hsum.trans (mul_le_mul_of_nonneg_left e2 h_o_nonneg.le)) dist_nonneg (by norm_num)
        _ = zmod_equidistribution_main.sieve_decay_power sc 6 := by ring
  have h_coeff_filter_2 : matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state finset_input modulus_exponent_shifted) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := sieve_decay_power_bounds.exists_close_point_with_property (w := w) kernel_nonzero h_product_lower h_close_point hΘ h_kappa_trans h_lower_bound_24 h_o_nonneg h_eq_image h_log_le_theta_3 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ h_varpi_ne_zero, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ zmod_equidistribution_main.sieve_decay_power sc 6
      rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_one, one_mul]
      exact hd
  have h_mem_cast : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := log_bound_26.trans last_arg
  have h_tower_bound_2 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h_card_le_m.trans (this.trans (pow_le_pow_7.trans map_r_eq_s))
  have third_component_4 : ∀ v, Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))
      (matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) (zmod_equidistribution_main.sieve_decay_power sc 7) := fun v =>
    pairing_pattern_structure.le_act_composition_bound (B := (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) h_omega_tends_zero final_assembly_result hinj kernel_nonzero h_close_point h_cast_left h_mem_cast h_tower_bound_2 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / modulus_exponent_shifted := ⟨_, rfl⟩
  have h_filter_nonzero : (0 : ℝ) < modulus_exponent_shifted := by linarith
  have g_nonzero_tau : 0 ≤ τ := by rw [hτ]; positivity
  have tau_n_le_inv_j : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * modulus_exponent_shifted := by rw [hτ, div_mul_cancel₀ _ h_filter_nonzero.ne']
  have h_tau_le_inv : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ h_filter_nonzero, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q' := by positivity
    have h_kappa_bound_6 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
      linarith
    have h_t_pow_bound_4 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ analytic_approx (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_kappa_bound_6 (by positivity)) zero_character_bounded_denominator
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left h_t_pow_bound_4 zero_character_bounded_denominator
      _ ≤ modulus_exponent_shifted := hq'
  have hτ1 : τ ≤ 1 := h_tau_le_inv.trans (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx))
  have h_varpi_pos : 0 < ϖ := NNReal.coe_pos.mp h_varpi_ne_zero
  have key := house_one_le_one_house_function_and_theta_polynomials (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (modulus_exponent_shifted := modulus_exponent_shifted) (N₁ := q')
    (𝓔 := 𝓔) (finset_input := finset_input) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound)
    (δ := δ) (δ' := zmod_equidistribution_main.sieve_decay_power sc 7) (o := zmod_equidistribution_main.sieve_decay_power sc 6) (e := zmod_equidistribution_main.sieve_decay_power sc 7) (S := Θ ^ C) (τ := τ)
    h_omega_tends_zero final_assembly_result h_varpi_pos lam_ge_hundred map_r_eq_s hinj kernel_nonzero kernel_nonzero_2 h_p_adic_prop h_card_iterated_bound coeff_in_filter h_e_pow_le_poly hδ h_e_pow_le_poly third_component_4 infimum_related_value g_nonzero_tau hτ1 tau_n_le_inv_j h_coeff_filter_2 box_extension_bound ζ hζ hle
  refine matrix_word_data.le_monotone_in_delta key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact map_r_eq_s.trans (h1.trans (le_self_pow₀ analytic_approx (by norm_num)))
  have h_comp_cond : sqrt_three_tau_power_plus_tau_h τ (Θ ^ C) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 :=
    (spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition.bound_by_inv_T_sq_box_coordinate_decomposition_3 h_sc_lower_bound g_nonzero_tau h_tau_le_inv (by positivity) hS2).trans
      (sieve_decay_power_bounds.lower_bound_2_over_T_squared sc h_sc_lower_bound)
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ (Θ ^ C) := by unfold sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_cond_2 : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ ((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 7 :=
    mul_le_mul_of_nonneg_left frac_tail_sum_le (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 6) ≤ Co * (((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 7) :=
    mul_le_mul_of_nonneg_left a1 h_cond_2
  have a3 : 100 * (m : ℝ) * sqrt_three_tau_power_plus_tau_h τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) h_comp_cond transition_matrix_existence (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg h_cond_2 hδ, mul_nonneg h_cond_2 h_e_pow_le_poly, mul_nonneg hm0 h_e_pow_le_poly, mul_nonneg (mul_nonneg h_cond_2 hm0) h_e_pow_le_poly]

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
