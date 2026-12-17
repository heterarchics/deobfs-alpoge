module
public import Proofs.decay_index_compression
public import Proofs.bounded_index_compression_4
public import Proofs.solution_transport_bounds
public import Proofs.bounded_index_compression_3
public import Proofs.iterative_decoupling
public import Proofs.sieve_parity_spectral_tools
public import Proofs.sieve_hypothesis_bundle
public import Proofs.diophantine_sieve_data
public import Proofs.bounded_approximation_decay
public import Proofs.real_power_descent_estimate
public import Proofs.root_monotonicity_diophantine
public import Proofs.sieve_support_threshold
public import Proofs.sieve_integral_entropy_bounds
public import Proofs.log_theta_power_bounds
public import Proofs.polynomial_theta_error
public import Proofs.analytic_inequality_bound
public import Proofs.theta_error_bounds
public import Proofs.good_triple_cardinality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open Classical

set_option maxHeartbeats 800000 in
theorem main_compression_bound_bounded_index_compression (hH : uniform_nonempty_property) : ∃ (h_threshold C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {local_embedding : Φ × Fin (sc.n + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν U δ δ₁ lie_algebra_map_structure r_real : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    large_params_struct h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data →
    sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) local_embedding k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ lie_algebra_map_structure → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * lie_algebra_map_structure →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ r_real → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * r_real → r_real ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ witt_vector_root_data → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * ceiling_step_count (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ witt_vector_root_data → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    existence_of_struct_with_lwe_rounding_property w sc h η sc.n (Λ := Fin N × product_with_bounded_index Φ (1 / 20) sc.n h₀) (fun α => count_from_product_element η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (lie_algebra_map_structure + sc.n * r_real + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨param_zero, C₁, C, spectrum_map_comp, h_param_13⟩ := main_existence_bound_bounded_index_compression hH
  obtain ⟨term_coxbla, C₂, h_smooth_number_bound⟩ := main_descent_or_decimation_estimate hH
  obtain ⟨indexed_c, h_intro_var_9⟩ := main_iteration_step_bounded_index_compression
  obtain ⟨cf, unit_factorization_2⟩ := existence_of_enlarged_solution
  obtain ⟨h_composition, C₃, hSup⟩ := existence_of_bounded_approximation_with_exponential_decay hH
  obtain ⟨h_main_exists, C₄, bounded_approx_result⟩ := existence_of_bounded_approximation_zero_shift hH
  obtain ⟨h_sieve_param, h_continuous_5⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (indexed_c + cf + 10 ^ 6)
  refine ⟨param_zero + term_coxbla + h_composition + h_main_exists + h_sieve_param, C₁ + C₂ + C₃ + C₄ + (indexed_c + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [spectrum_map_comp], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := h_param_13 ce (by omega)
  obtain ⟨c₂, hS⟩ := h_smooth_number_bound ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := bounded_approx_result ce (by omega)
  obtain ⟨h_witness_20, hF⟩ := h_continuous_5 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + h_witness_20 + indexed_c + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ local_embedding k₀ D R o ν U δ δ₁ lie_algebra_map_structure r_real hx hSt hN hk₀ hX h_zero_locus_line
    extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6 lie_map_nonneg h_norm_bound_41 h_o_nonneg h_bound_127 h_nonneg_12 h_arg_2 h_sigma_nu_image h_join_val_diff h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 h_log_bound_32 h_ineq_3 hneq he''
    coeff_complex_height_bound hG hnn hN1 hN2 norm_le_one_2 h_infimum h_scaled_bound_12 is_min_on_point h_compact_covering
  obtain ⟨h_omega_tends_zero, he, h_witness_24, h_obtain_4, h_lo_bounded, -, parameter_constraints_main, -, h_scaled_bound_le_threshold, height_product_bound⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := h_omega_tends_zero.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) field_descent_to_polynomial
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have h_u_exists := polynomial_theta_error_bounds.log_lower_bound_for_large_T field_descent_to_polynomial
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have one_le_theta : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have b_field : witt_vector_root_data ≤ Θ := hSt.w_le_theta
  have h_theta_ineq : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ one_le_theta (by omega)).trans h_scaled_bound_le_threshold
  have hps := polynomial_theta_error_bounds.theta_power_times_const_le_T_inv hΘ h_theta_ineq
  have existence_special_eigenvector := polynomial_theta_error_bounds.theta_power_times_const_le_T_inv_1000 field_descent_to_polynomial hΘ h_theta_ineq
  have theta_pow_le_u : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_theta hk) (by positivity)) existence_special_eigenvector
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := polynomial_theta_error_bounds.T_power_monotone_exponent field_descent_to_polynomial (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ one_le_theta : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have h_mem_t : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans height_product_bound
  have h_ring_hom_right_inv : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans h_mem_t
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith only [h_ring_hom_right_inv]
  have h_log_le_10 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le h_ring_hom_right_inv)
  have h_log_bound_132 : Real.log sc.T ≤ witt_vector_root_data := h_log_le_10.trans hSt.hT
  have h_extra_bound_2 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log valuation_subring_integral (by linarith only [h_witness_24, h_obtain_4, h_lo_bounded])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.h_threshold_8
  have n_le_theta : (sc.n : ℝ) ≤ witt_vector_root_data := polynomial_theta_error_bounds.le_of_mul_le_of_one_le_x (by linarith only [h_u_exists, h_extra_bound_2]) (by positivity) hSt.param_b_n_k_product
  have derivation_valuation_transfer_from_hypotheses := polynomial_theta_error_bounds.le_of_mul_le_of_one_le_x (by linarith only [h_u_exists, h_log_le_10]) (by positivity) hSt.log_bound_31
  push_cast at derivation_valuation_transfer_from_hypotheses
  have hc_le_n : C * 10 ^ 7 ≤ sc.n := by
    linarith only [derivation_valuation_transfer_from_hypotheses, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_witness_20, Nat.cast_nonneg (α := ℝ) indexed_c,
      Nat.cast_nonneg (α := ℝ) cf]
  have pair_elim_add_cf_le_n : (indexed_c : ℝ) + cf ≤ sc.n := by
    linarith only [derivation_valuation_transfer_from_hypotheses, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_witness_20]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.h_eta_pos_4
  have h_extra_43 : η ≤ 1 / 10000 := hSt.step.eta_le_s_neg_three
  have h_inv_eta_le_theta : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := h_infimum.trans b_field
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have s_comp_c_eq := polynomial_theta_error_bounds.card_formula_polynomial_theta_error_bounds Φ sc.n
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have log_two_le_theta_2 : (eq : ℝ) * Real.log 2 ≤ Θ := h_log_bound_32.trans b_field
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [spectrum_map_comp]
  have poly_sum_expr := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := polynomial_theta_error_bounds.each_part_bounded_by_scaled_sum hK0 (mul_nonneg (by positivity) poly_sum_expr) hsr is_min_on_point
  have h_choice_4 := Real.sqrt_nonneg η
  have h_symplectic_hypothesis : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (polynomial_theta_error_bounds.each_part_bounded_by_scaled_sum hK0 (mul_nonneg (by positivity) (add_nonneg h_delta_nonneg_3 h_choice_4)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact h_compact_covering)).1
  have zero_in_ideal : 0 ≤ o₁ sc := Real.rpow_nonneg valuation_subring_integral.le _
  have theta_error_bound : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := polynomial_theta_error_bounds.T_neg_cube_root_times_theta_const_le_one field_descent_to_polynomial hΘ h_theta_ineq
  have h_theta_nonneg : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_theta_4 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using theta_pow_le_u 1 (by norm_num)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have sc_norm_le_theta : (sc.n : ℝ) ≤ Θ := n_le_theta.trans b_field
  have h_sc_times_1000_le_theta : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (h_u_exists.trans h_extra_bound_2) quadratic_form_real_part_nonnegativity, hSt.param_b_n_k_product, b_field]
  have ten_pow_seven_le_theta : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [hc_le_n, spectrum_map_comp, sc_norm_le_theta]
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) field_descent_to_polynomial
  have t_le_pow_bound : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_le_theta_3 : Real.log sc.T ≤ Θ := h_log_bound_132.trans b_field
  have eta_le_one : η ≤ 1 := by linarith only [h_extra_43]
  have h_le_sqrt_2 := polynomial_theta_error_bounds.le_sqrt_of_le_one hη.le eta_le_one
  have h_log_height_nonneg_4 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [h_delta_nonneg_3, delta_sum_nonneg, h_choice_4]
  have h_theta_bound_12 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine h_le_sqrt_2.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (h_le_sqrt_2.trans (by linarith only [h_delta_nonneg_3, delta_sum_nonneg])) (le_mul_of_one_le_left h_log_height_nonneg_4 (by linarith only [hn2]))
  have o_in_nhds : o₁ sc ≤ η := polynomial_theta_error_bounds.o_le_eta_from_product_bound hη h_inv_eta_le_theta zero_in_ideal theta_error_bound
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    polynomial_theta_error_bounds.o_le_sqrt_n_over_P one_le_theta (by linarith only [hn2]) (by positivity) hP zero_in_ideal theta_error_bound
  have h_comap_over : o₁ sc ≤ 1 := by linarith only [o_in_nhds, eta_le_one]
  have log_height_bound_9 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨l_ne_one, h_lo, h_lower_endpoint_bound⟩ := polynomial_theta_error_bounds.card_bounds Φ sc.n h₀ norm_le_one_2
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX h_zero_locus_line extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6
    h_o_nonneg h_bound_127 h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 h_nonneg_12 h_sigma_nu_image h_join_val_diff h_log_bound_32 h_ineq_3 he'' coeff_complex_height_bound
  have h_pow_nonneg_2 : ((2 ^ (h₀ + 1) * Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [s_comp_c_eq, pow_succ]; exact polynomial_theta_error_bounds.poly_bound_theta_40 hΘ (by positivity) hP (by positivity) hM quadratic_form_real_part_nonnegativity sc_norm_le_theta
  have h_partial_rref_pow := partial_rref_form.pow (j := 40) hx (by norm_num) h_pow_nonneg_2
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have h_surjection_exists : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [extension_defect, theta_pow_le_u 20 (by norm_num), pow_nonneg h_theta_nonneg 20]
  have surjection_witness : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [threshold_bound_indexing_construction, pow_nonneg h_theta_nonneg 20]
  have h_d1_nonneg : 0 ≤ (ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [spectrum_map_comp]) height_bound_with_discriminant_height_and_lattice_definitions.le) (by positivity)) (by positivity)) (by linarith only [h_arg_2]))
  have ceiling_step_expr : (ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) ≤ h * Θ ^ 40 := by
    rw [polynomial_theta_error_bounds.ceiling_step_count_linear_at_one_twentieth, polynomial_theta_error_bounds.total_step_count_linear_at_one_twentieth, s_comp_c_eq]
    exact polynomial_theta_error_bounds.D1_lt_d hΘ spectrum_map_comp hc_le_n sc_norm_le_theta (by positivity) hM height_bound_with_discriminant_height_and_lattice_definitions.le hD0 h_threshold_bound_6 h_arg_2 h_join_val_diff
  have tail_sum_nonneg_3 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_o_nonneg) (mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral.le _))
  have h_theta_error_bound : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := polynomial_theta_error_bounds.theta_error_decay_bound field_descent_to_polynomial hΘ h_theta_ineq h_o_nonneg h_bound_127
  have epsilon1_nonneg : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have h_eps_le_one : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := polynomial_theta_error_bounds.sqrt_nX_bound hP1 hKs
  have h_e_le_eq : e'' ≤ eq := by omega
  have h_log_bound_43 : (e'' : ℝ) * Real.log 2 ≤ witt_vector_root_data :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_e_le_eq) (Real.log_nonneg one_le_two)) h_log_bound_32
  obtain ⟨e', h_e_prime, h_idempotent_approx_2, s₂, hA₂⟩ := hS hx h_partial_rref_pow (fun α => remainder_poly_coefficient_bound hN α) le_rfl h_surjection_exists surjection_witness
    (by positivity) le_rfl h_d1_nonneg ceiling_step_expr tail_sum_nonneg_3 h_theta_error_bound epsilon1_nonneg h_eps_le_one h_log_bound_43 (by omega) h_scaled_bound_12 s₁
  have h_degree_bound_17 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, h_idempotent_approx_2]
  have h_leq_2 : e' ≤ eq := le_trans h_e_prime h_e_le_eq
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_leq_2) (Real.log_nonneg one_le_two)
  have zero_character_bounded_denominator : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_bound_apply := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [threshold_bound_indexing_construction, htT, h_log_le_theta_3, h_theta_4, pow_nonneg h_theta_nonneg 20, pow_nonneg h_theta_nonneg 40, height_of_finite_family_nonneg]))
  have h_div_le_3 : sc.e ≤ (sc.T ^ indexed_c)⁻¹ := he.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h_log_bound_98 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) h_degree_bound_17)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have coordinate_satisfies_H : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have h_two_q_le_exp : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.h_threshold_8 hneq)
    linarith only [mul_le_mul h_two_q_le_exp linear_le_tower.le (by norm_num) (Nat.cast_nonneg eq)]
  have card_eq_product : (Fintype.card (integral_section_main Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (integral_section_main Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [s_comp_c_eq]
  have hct := polynomial_theta_error_bounds.product_bound_theta_110 hΘ (by positivity) hM quadratic_form_real_part_nonnegativity sc_norm_le_theta (by positivity) hP zero_character_bounded_denominator log_two_le_theta_2
  have h_card_subtype_le : (Fintype.card (integral_section_main Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [card_eq_product]; linarith only [hct, theta_pow_le_u 110 (by norm_num), height_of_finite_family_nonneg]
  have finrank_eq_card_x : (Fintype.card (integral_section_main Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans h_card_subtype_le (by linarith only [htT, height_of_finite_family_nonneg])
  have h_intro_var_30 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [theta_pow_le_u 160 (by norm_num), htT, height_of_finite_family_nonneg]
  have hdk := polynomial_theta_error_bounds.shifted_product_bound hΘ (by positivity) hP h_d1_nonneg ceiling_step_expr h_ring_hom_right_inv (theta_pow_le_u 41 (by norm_num))
  have h_approx_bound_24 : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, height_of_finite_family_nonneg, t_le_pow_bound]) height_bound_with_discriminant_height_and_lattice_definitions.le
  have mul_ineq : 2 ^ h₀ * ((ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have h_log_height_nonneg_4 : 0 ≤ 2 ^ h₀ * ((ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_d1_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le)
    linarith only [hdk, h_approx_bound_24, h_log_height_nonneg_4]
  have tail_in_u : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, log_two_le_theta_2, h_log_le_theta_3, extension_defect, h_theta_4, theta_pow_le_u 20 (by norm_num), theta_pow_le_u 40 (by norm_num), height_of_finite_family_nonneg]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have h_pair_elim : (indexed_c : ℝ) ≤ Θ := by linarith only [pair_elim_add_cf_le_n, sc_norm_le_theta, Nat.cast_nonneg (α := ℝ) cf]
  have H_product_rule : ((indexed_c : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((indexed_c : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [h_pair_elim, hh₀, hΘ]) h_log_le_theta_3 h_lt_ne_zero (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have eighth_arg : 3 * sc.n * Real.log sc.Y + (indexed_c + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.param_b_n_k_product, b_field, H_product_rule, extension_defect, h_theta_4, theta_pow_le_u 20 (by norm_num), theta_pow_le_u 40 (by norm_num), theta_pow_le_u 2 (by norm_num), height_of_finite_family_nonneg]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [threshold_bound_indexing_construction, h_log_le_theta_3, h_theta_4, pow_nonneg h_theta_nonneg 20, pow_nonneg h_theta_nonneg 40, height_of_finite_family_nonneg]
  obtain ⟨s₃, dense_in⟩ := h_intro_var_9 h_omega_tends_zero h_div_le_3 h_bound_apply.1 (fun α => product_fin_variant h₀ (fun x => remainder_poly_coefficient_bound hN x) α)
    hN.h_pos hN.h_r_ge_one_2 norm_le_one_2 h_log_bound_98 hqz coordinate_satisfies_H h_bound_apply.2 h_card_subtype_le parameter_constraints_main h_intro_var_30 finrank_eq_card_x mul_ineq tail_in_u eighth_arg hUt s₂
  have h_u_applied := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.h_lower_bound_31]) le_rfl
    (by linarith only [threshold_bound_indexing_construction, h_log_le_theta_3, h_theta_4, pow_nonneg h_theta_nonneg 20, pow_nonneg h_theta_nonneg 40, height_of_finite_family_nonneg, h_lt_ne_zero])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega)))
  have z_sub_x_ne_zero : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have forall_index : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [z_sub_x_ne_zero]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) h_degree_bound_17) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left linear_le_tower.le quadratic_form_real_part_nonnegativity, quadratic_form_real_part_nonnegativity]
  have transcendence_linear_dependence_from_unique_derivation : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [z_sub_x_ne_zero]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left linear_le_tower.le quadratic_form_real_part_nonnegativity, quadratic_form_real_part_nonnegativity]
  have cumulative_implication : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h_u_exists h_lt_ne_zero]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [log_height_bound_9, hq, h_lt_ne_zero, mul_le_mul_of_nonneg_left linear_le_tower.le quadratic_form_real_part_nonnegativity]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have h_exp_bound_16 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h_q_2 : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [h_q_2, h_degree_bound_17]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left cumulative_implication (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have h_one_le_n_2 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ one_le_theta) hN1
  have n_ge_one : 1 ≤ N := by exact_mod_cast h_one_le_n_2
  have h_l_exists_2 : (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right h_lo zero_character_bounded_denominator
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ one_le_theta (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg valuation_subring_integral.le (1 / 10 ^ 5 : ℝ)]
  have aeval_cone_gen_resultant : (N * Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact polynomial_theta_error_bounds.product_decay_bound_polynomial_theta_error_bounds analytic_approx (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) zero_character_bounded_denominator) h_l_exists_2
  have h_meet_step : (N * Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans aeval_cone_gen_resultant (by linarith only [htT, height_of_finite_family_nonneg])
  have h_contradiction : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have theta_power_bound_6 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ analytic_approx
    linarith only [theta_pow_le_u 160 (by norm_num), htT, height_of_finite_family_nonneg, this, t_plus_s1_ne]
  have theta_pow_bound_7 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := polynomial_theta_error_bounds.power_bound_by_N hΘ analytic_approx hN1
  have h_nonneg_expression_2 : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) zero_in_ideal
  have h_bound_expr : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := polynomial_theta_error_bounds.linear_bound_small_product hP1 hη.le h_theta_bound_12 hKs hsr hKr h_comap_over
  have h_nonneg_expr_3 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) tail_sum_nonneg_3) (Real.rpow_nonneg valuation_subring_integral.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr valuation_subring_integral.le))
  have h_theta_bound_5 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    polynomial_theta_error_bounds.zeta_sum_tail_bound field_descent_to_polynomial hΘ h_theta_ineq tail_sum_nonneg_3 h_theta_error_bound
  have h_red := integral_entropy_sieve_bounds.y_component_error_bound h_omega_tends_zero h_ring_hom_right_inv hSt.h_eta_pos_4 (hSt.step.eta_le_s_neg_three.trans_eq (by norm_num)) h_nonneg_expression_2 s₃
  have analytic_coord_subalg : (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [sc_norm_le_theta, one_le_theta]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [ten_pow_seven_le_theta]) h3]
    linarith only [h_lo, e1, e2]
  have exp_norm_squared_eq_one := polynomial_theta_error_bounds.norm_from_origin field_descent_to_polynomial hΘ hps htT h_one_le_n_2 hN2 (Nat.cast_nonneg _) analytic_coord_subalg quadratic_form_real_part_nonnegativity
    (by linarith only [h_sc_times_1000_le_theta, hΘ]) h_nonneg_expression_2 h_bound_expr h_nonneg_expr_3 h_theta_bound_5 h_lt_ne_zero h_log_le_theta_3
  have hlg := polynomial_theta_error_bounds.log_square_lower_bound field_descent_to_polynomial h_mem_t
  have h_rank_nonneg : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_ring_hom_right_inv (one_le_pow₀ analytic_approx))
  have h_bound_26 : (N : ℝ) * (2 ^ h₀ * ((ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have h_log_height_nonneg_4 : 0 ≤ 2 ^ h₀ * ((ceiling_step_count (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_d1_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le)
    refine polynomial_theta_error_bounds.combined_error_bound_polynomial_theta_error_bounds analytic_approx (Nat.cast_nonneg _) h_contradiction h_log_height_nonneg_4 ?_ h_rank_nonneg hlg
    have h_t_mem_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, height_of_finite_family_nonneg]
    calc _ ≤ (2 ^ h₀ * ((ceiling_step_count (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg h_log_height_nonneg_4 valuation_subring_integral.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk valuation_subring_integral.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_t_mem_t height_bound_with_discriminant_height_and_lattice_definitions.le) valuation_subring_integral.le
      _ = h * sc.T ^ 2 := by ring
  have h_lower_bound_32 : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le l_ne_one (by linarith only [quadratic_form_real_part_nonnegativity])
    have := mul_nonneg h_nonneg_expression_2 (Real.sqrt_nonneg (Fintype.card (product_with_bounded_index Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, h_nonneg_expr_3]
  have h_log_bound_21 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, log_two_le_theta_2, h_log_le_theta_3, extension_defect, h_theta_4, theta_pow_le_u 20 (by norm_num), theta_pow_le_u 40 (by norm_num), height_of_finite_family_nonneg]
  have h_upper_bound_5 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [pair_elim_add_cf_le_n, sc_norm_le_theta, Nat.cast_nonneg (α := ℝ) indexed_c]
    have f_e_times_bound : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) h_log_le_theta_3 h_lt_ne_zero (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.param_b_n_k_product, b_field, f_e_times_bound, extension_defect, h_theta_4, h_log_le_theta_3, theta_pow_le_u 20 (by norm_num), theta_pow_le_u 40 (by norm_num),
      theta_pow_le_u 2 (by norm_num), height_of_finite_family_nonneg]
  have h_main_ineq : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [threshold_bound_indexing_construction, h_log_le_theta_3, h_theta_4, pow_nonneg h_theta_nonneg 20, pow_nonneg h_theta_nonneg 40, height_of_finite_family_nonneg, h_lt_ne_zero]
  have valuation_power_ratio_2 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have iterated_tower_bounds_2 : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this iterated_tower_bounds_2
  haveI := nonempty_bounded_index_compression (r := sc.n) norm_le_one_2
  haveI : Nonempty (product_with_bounded_index Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', h_kahler_diff⟩ := unit_factorization_2 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (lie_algebra_map_structure + sc.n * r_real + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    h_omega_tends_zero hef h_u_applied.1 (fun α => property_via_bounded_index_compression_3 hSt.h_eta_pos_4 (hSt.step.eta_le_s_neg_three.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos forall_index hqz coordinate_satisfies_H h_u_applied.2 transcendence_linear_dependence_from_unique_derivation h_exp_bound_16 parameter_constraints_main n_ge_one aeval_cone_gen_resultant h_meet_step h_contradiction theta_power_bound_6 theta_pow_bound_7 exp_norm_squared_eq_one h_bound_26 h_lower_bound_32 h_log_bound_21 h_upper_bound_5 h_main_ineq
    (by rw [polynomial_theta_error_bounds.ceiling_step_count_linear_at_one_twentieth, polynomial_theta_error_bounds.total_step_count_linear_at_one_twentieth, s_comp_c_eq]
        exact polynomial_theta_error_bounds.complex_polynomial_inequality_polynomial_theta_error_bounds hP1 h_one_le_n_2 hM1 hn2 spectrum_map_comp height_bound_with_discriminant_height_and_lattice_definitions hD0 h_norm_bound_41 lie_map_nonneg h_arg_2 h_lower_endpoint_bound h_rank_nonneg valuation_power_ratio_2)
    (polynomial_theta_error_bounds.analytic_inequality_bound_polynomial_theta_error_bounds h_one_le_n_2 l_ne_one hn2 (by exact_mod_cast hneq) zero_character_bounded_denominator (by linarith only [mul_le_mul_of_nonneg_left h_log_two_2.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      h_nonneg_expression_2 h_bound_expr h_nonneg_expr_3 h_theta_bound_5 h_u_exists hnn)
    (polynomial_theta_error_bounds.sqrt_N_weighted_inequality field_descent_to_polynomial hΘ h_theta_ineq h_one_le_n_2 h_o_nonneg)
    (polynomial_theta_error_bounds.dominated_by_K_times_linear hK0 hP1 hη.le h_theta_bound_12 hsr zero_in_ideal hOr) s₃ h_red
  have h_o1_sqrt_bound : o₁ sc ≤ Real.sqrt η := o_in_nhds.trans h_le_sqrt_2
  have h_theta_pow_le : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', mono_in_U_delta ?_ ?_ (h_kahler_diff _ (dense_in _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ one_le_theta (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ one_le_theta (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ one_le_theta (by norm_num)
    linarith only [a1, a2, a3, h_theta_pow_le, h_log_le_theta_3, pow_nonneg h_theta_nonneg 499]
  · rw [pow_succ]
    exact polynomial_theta_error_bounds.dominated_by_K_P_times_delta_sqrt hK0 hP1 h_delta_nonneg_3 hη.le eta_le_one zero_in_ideal h_o1_sqrt_bound

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
