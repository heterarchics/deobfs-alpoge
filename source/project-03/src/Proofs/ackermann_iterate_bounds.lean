import Proofs.ackermann_iterate_bounds_3
import Proofs.gaussian_theta_ackermann_bounds
import Proofs.smooth_frame_composite_bound

namespace bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation bounded_height_framework.recursive_bound_theorems.effective_height_bound_results matrix_quadratic_forms
open scoped Nat

theorem extract_state : verification_structure_A := by
  have h_aeval_nonzero := lindemann_weierstrass_zero_set_and_aeval theta_function_analytic_on_univ zero_set_of_analytic_function_is_null
  have theta_deriv_indep : jacobian_nonvanishing := theta_derivative_independence_implies_jacobian_nonvanishing_gaussian_theta_transformations_2 theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities
  have hU := contradiction_implies_uniqueness_instance valuation_contradiction_for_unit_root_gaussian_theta_transformations_2
  have hT := valuation_uniqueness_instance hU
  exact ⟨valuation_subring_extension_property_holds, transcendence_basis_extension_main_gaussian_theta_transformations, scalar_proportionality_preserved_under_base_change,
    full_derivation_bound_proved
      (derivation_extension_implies_main (strong_derivation_ext_implies_weak_gaussian_theta_transformations_3 main_derivation_extension_result))
      (tower_from_dvr_propagation_result (discrete_and_henselian_implication discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_3 hT))
      (main_theorem_gaussian_theta_transformations_4 (valuation_uniqueness_implies_norm_membership hU) (ramification_property_implies_conclusion
        (main_result_gaussian_theta_transformations_13 hU discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_3 hT)))
      (main_implication_backward_proof (property_implication_chain_conclusion valuation_separation_property_theorem hU)),
    nonvanishing_implies_bounded_ratios_assertion (lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_2 nonvanishing_of_period_matrix_gaussian_theta_transformations_3),
    main_ax_lindemann_weierstrass_theorem nonvanishing_of_period_matrix_gaussian_theta_transformations_3 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null theta_deriv_indep
      polynomial_span_from_ideal_vanishing
      (algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_3 theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities homogeneous_poly_span_dim_bound_gaussian_theta_transformations_2 ideal_containment_for_large_multiples_gaussian_theta_transformations_2)
      local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_3 (conditional_main_implication nondegenerate_implies_constant_property
        (fun _ => ⟨2, two_pos, fun _ hM hd => property_for_even_M hM (even_iff_two_dvd.mpr hd)⟩)
        theta_function_analytic_on_univ h_aeval_nonzero theta_deriv_indep (main_result_14 theta_function_analytic_on_univ h_aeval_nonzero))
      lindemann_weierstrass_zero_set_and_aeval main_result_14 main_result_gaussian_theta_transformations_20 main_theorem_chain_to_local_and_global_adjoin
      main_theorem_public_alias main_result_gaussian_theta_transformations_14 partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_3,
    base_case_main_existence_gaussian_theta_transformations, degree_bound_explicit_formula_instance, compatible_field_morphism_base_case, main_result_gaussian_theta_transformations_25,
    discriminant_bound_with_explicit_error_gaussian_theta_transformations, algebraic_independence_transfer_base_case⟩

noncomputable def explicit_exponent_sequence : ℕ → ℕ :=
  scaled_bound_quantity_definition g_function_bound product_nk ceiling_function_nat (fun _ => 4) (fun _ => 12) four_times_factorial_power_bound

theorem base_bound_composition_holds : level_function_with_bounds explicit_exponent_sequence factorial_of_bound tower_bound_explicit_matrix_quadratic_forms decay_bound_coefficient :=
  product_length_bound_property (main_bound_conclusion_gaussian_theta_transformations busy_beaver_growth_bounds.1.1 busy_beaver_growth_bounds.1.2.1
    (B := ceiling_function_nat) bounded_ceiling_implies_nonvanishing four_case_theta_transform_verification
    (twelve_case_automorphy_determinant_verification even_congruence_lattice_membership_consequence theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities) busy_beaver_growth_bounds.1.2.2)
    coefficient_identity_gaussian_theta_transformations genus_is_positive fun _ _ hM hd => auxiliary_growth_implies_range_membership hM hd

def upper_bound_function_ackermann_iterate_bounds_3 (g M : ℕ) : ℕ := factorial_of_bound g M * (tower_bound_explicit_matrix_quadratic_forms g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem log_bound_inequality_ackermann_iterate_bounds_3 (g M : ℕ) : Real.log (factorial_of_bound g M * (tower_bound_explicit_matrix_quadratic_forms g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(decay_bound_coefficient g M)) ≤ upper_bound_function_ackermann_iterate_bounds_3 g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : decay_bound_coefficient g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [decay_bound_coefficient, one_div_pow]; push_cast; field_simp
  rw [upper_bound_function_ackermann_iterate_bounds_3, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (factorial_of_bound g M * (tower_bound_explicit_matrix_quadratic_forms g M)! ^ (6 * g)))]

theorem main_result_from_bound (S : smooth_frame_approximation_height_bounds.main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : single_map_equivalence_data.height_bound_property_admissible_structure_main_existence_3 M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, degree_bound_formula_smooth_frame_approximation_height_bounds M₁ (fun g => explicit_exponent_sequence g * explicit_exponent_sequence g) C₁ upper_bound_function_ackermann_iterate_bounds_3 g n d ≤ C g n d) :
    model_conductor_agreement ∧ height_bound_via_transfer_smooth_frame_approximation_height_bounds C ∧ existence_of_integral_extension_with_property C :=
  main_composite_bound extract_state S hθ base_bound_composition_holds (fun g M hM hd =>
    modular_inverse_implies_coprime_gaussian_theta_transformations_3 g M hM ((base_bound_composition_holds g).2 M hM hd).2.2.2.2.1) log_bound_inequality_ackermann_iterate_bounds_3 le

theorem iterated_bound_by_H {H : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    degree_bound_formula_smooth_frame_approximation_height_bounds M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.apply_G_le_next_iterate (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold degree_bound_formula_smooth_frame_approximation_height_bounds explicit_degree_bound_height_discriminant_degree_bounds
  refine h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 199) (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 198) ?_ (norm_finset_sum_le_padic_norm_bounds_and_embeddings h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply pointwise_bound_implies_binary_bound h h₁ | apply pointwise_bound_implies_binary_bound h h₂ | apply pointwise_bound_implies_binary_bound h h₃ | apply pointwise_bound_implies_binary_bound h hC
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient | beta_reduce

theorem ackermann_bound_result (S : single_map_equivalence_data.main_theorem_structure_entropy_axioms_and_sumset_bounds) (S' : smooth_frame_approximation_height_bounds.main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₃ : ℕ → ℕ → ℕ} (hA : single_map_equivalence_data.base_lift_conditions M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    model_conductor_agreement ∧ (height_bound_via_transfer_smooth_frame_approximation_height_bounds fun g n d => ack 28 (g + n + d + 5)) ∧ existence_of_integral_extension_with_property fun g n d => ack 28 (g + n + d + 5) := by
  have hN := all_bounds_conjunction_established
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (ackermann_bound_by_iterate_ackermann_iterate_bounds_3 (m := 25) (by omega) _)
  refine main_result_from_bound S' (ackermann_23_witness_bound S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (ack_iterate_bound_step (m := 26) (by omega) (iterated_bound_by_H (C₁ := fun t => ack 23 (t + 5)) (ack_iterate_five_derivation_bound (by omega))
    (fun g n => up (iterate_bound_ack6_to_ack9 hM g n) (by omega)) (fun g M => up ((busy_beaver_growth_bounds.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (two_variable_exponential_bound g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) bound_with_exponent_two_gaussian_theta_transformations_3 main_result_81
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (main_result_81 g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (iterate_ack_bound_algebraic_independence_bounding 27 5 _)

end bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
