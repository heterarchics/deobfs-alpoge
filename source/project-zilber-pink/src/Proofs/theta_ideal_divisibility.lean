module
public import Proofs.symplectic_congruence_level
public import Proofs.smooth_local_parametrization
public import Proofs.gaussian_theta_transformations_4
public import Proofs.theta_modular_chain
public import Proofs.gaussian_theta_nonvanishing
public import Proofs.gaussian_summability_theta_3
public import Proofs.analytic_zero_set_measure
public import Proofs.number_field_embeddings
public import Proofs.int_matrix_gaussian_theta
public import Proofs.galois_invariant_ideal
public import Proofs.coprime_fraction_localization
public import Proofs.transcendence_automorphism
public import Proofs.eigenvalue_theta_congruence
public import Proofs.scalar_matrix_congruence
public import Proofs.etale_localization_criterion
public import Proofs.etale_separable_criterion
public import Proofs.log_kappa_lattice_periodicity
public import Proofs.theta_nonvanishing_matrix
public import Proofs.prime_ideal_independence
public import Proofs.gaussian_summability_bounds_2
public import Proofs.algebraic_closure_embedding
public import Proofs.kernel_algebraic_nonvanishing
public import Proofs.gaussian_theta_action
public import Proofs.symplectic_period_matrix
public import Proofs.symplectic_spinning_action
public import Proofs.symplectic_fixed_point_torsion
public import Proofs.riccati_symmetrize_ring_hom
public import Proofs.gaussian_summability_bounds_4
public import Proofs.theta_functional_equation
public import Proofs.semilinear_poly_map
public import Proofs.gaussian_summability_theta
public import Proofs.theta_quasi_periodicity
public import Proofs.gaussian_theta_ideal_containment
public import Proofs.periodic_map_affine
public import Proofs.analytic_poly_prime_ideal
public import Proofs.theta_quasi_periodicity_4
public import Proofs.gaussian_theta_transformations_3
public import Proofs.gaussian_theta_transform
public import Proofs.theta_transform_scaling
public import Proofs.prime_subfield_specialization
public import Proofs.theta_eval_ideal_kernel
public import Proofs.twisted_polynomial_analytic
public import Proofs.quadratic_form_positive_definite

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix MvPolynomial

theorem uniform_level_divisibility_conjecture_under_full_hypotheses
    (spinning_well_defined : spinning_well_defined_on_symplectic) (hMul : spinning_action_laws) (evaluate_at_onepoint : spinning_fixed_point_torsion)
    (h_finite_order_id : finite_order_implies_identity_n3) (h_theta_diff_2 : differentiability_of_theta_series)
    (diff_implies_prime : differentiability_implies_prime_ideal) (hQP : theta_quasi_periodicity_gaussian_theta_transformations_3) (hB : theta_modular_transformation_gaussian_theta_transformations_3)
    (h_implication_1 : main_implication_chain_1_gaussian_theta_transformations) (h_chain_2_gauss : main_implication_chain_2_gaussian_theta_transformations) (implication_chain_3_2 : main_implication_chain_3_gaussian_theta_transformations)
    (h_periodic_affine : periodic_differentiable_is_affine) (h_secondary_chain : secondary_implication_chain_gaussian_theta_transformations)
    (h_main_implication_2 : main_implication_chain_gaussian_theta_transformations_12) (h_theta_diff : theta_function_differentiable_gaussian_theta_transformations)
    (h_quasi_periodicity : quasi_periodicity_implies_exp_form_gaussian_theta_transformations_3) (h_main_implication_7 : main_implication_chain_4_gaussian_theta_transformations)
    (conditional_congruence_2 : conditional_congruence) (symplectic_faithful : symplectic_action_faithful) (h_identity_fixes_period : identity_fixes_period_matrix)
    (mod4_lift : lift_mod4_nonvanishing) (theta_nonvanishing : theta_nonvanishing_gaussian_theta_transformations_4) (hInj : theta_proportional_implies_lattice_shift)
    (theta_deriv_indep : theta_derivatives_linearly_independent) (homog_vanishing : homogeneous_vanishing_N_ge_2) (h_zero_locus_line : theta_zero_locus_is_line)
    (h_theta_transform_4 : theta_transformation_under_symplectic) (h_smooth_param : smooth_local_parametrization)
    (h_smooth_param_2 : uniform_smooth_parametrization) : uniform_level_divisibility_conjecture := by
  have hE := h_implication_1 homog_vanishing theta_nonvanishing h_zero_locus_line
  have h_inj_result := h_chain_2_gauss hInj theta_deriv_indep theta_nonvanishing
  have h_applied_result := implication_chain_3_2 hQP hInj
  have left_kernel_of_one_minus_eps := h_secondary_chain hQP theta_nonvanishing (h_main_implication_2 h_theta_diff theta_nonvanishing hInj hQP h_quasi_periodicity)
  have hS := conditional_congruence_2 h_theta_transform_4 (h_main_implication_7 theta_nonvanishing)
  have h_applied_lemma := diff_implies_prime h_theta_diff_2
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := existence_of_level_m0_equivalence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    existence_of_level_congruence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps spinning_well_defined hMul h_identity_fixes_period symplectic_faithful g
  obtain ⟨M₃, h_m3_exists, h4, threshold_bound_3⟩ := h_smooth_param_2 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM eval_homogeneous_division_equivalence => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ eval_homogeneous_division_equivalence)
  · exact congruence_implies_fixed_point_identity g M hMul evaluate_at_onepoint h_finite_order_id
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ eval_homogeneous_division_equivalence))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ eval_homogeneous_division_equivalence
    refine ⟨?_, fun s hs => h_smooth_param _ (theta_ideal g M) _ (h_applied_lemma g M) (threshold_bound_3 M hM h3 s hs)⟩
    choose u hu hnot using mod4_lift g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, boolean_component_weight⟩ := (h_applied_lemma g M).prod_mem_iff.mp hmem
    exact hnot v boolean_component_weight

theorem reduced_hypotheses_imply_uniform_level_divisibility (theta_nonvanishing : theta_nonvanishing_gaussian_theta_transformations_4) (hInj : theta_proportional_implies_lattice_shift)
    (theta_deriv_indep : theta_derivatives_linearly_independent) (homog_vanishing : homogeneous_vanishing_N_ge_2) (h_zero_locus_line : theta_zero_locus_is_line)
    (h_chain_2_gauss : main_implication_chain_2_gaussian_theta_transformations) (h_theta_transform_4 : theta_transformation_under_symplectic)
    (h_smooth_param : smooth_local_parametrization) (h_smooth_param_2 : uniform_smooth_parametrization) : uniform_level_divisibility_conjecture :=
  uniform_level_divisibility_conjecture_under_full_hypotheses spinning_well_defined_on_symplectic_instance main_result_instance_gaussian_theta_transformations_3
    spinning_fixed_point_has_finite_order main_result_22 main_theta_series_differentiability
    differentiability_implies_prime_ideal_main theta_quasi_periodicity_main theta_modular_transformation_proportionality
    theta_equivalence_periodic_chain h_chain_2_gauss theta_quasi_periodicity_implication_chain periodic_differentiable_is_affine_main
    main_result_via_secondary_implication functional_equation_from_differentiability_and_quasi_periodicity riemann_theta_function_differentiable
    quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2 main_implication_chain_4_result conditional_congruence_from_theta_properties
    symplectic_action_faithful_holds identity_fixes_period_matrix_proof main_result_gaussian_theta_transformations_6 theta_nonvanishing hInj theta_deriv_indep homog_vanishing
    h_zero_locus_line h_theta_transform_4 h_smooth_param h_smooth_param_2

theorem theta_ideal_is_prime : ideal_is_prime_gaussian_theta_transformations_3 :=
  differentiability_implies_prime_ideal_main main_theta_series_differentiability

theorem etale_criterion_with_multiple_generators : etale_multiple_generator_criterion :=
  single_generator_implies_multi_generator_etale etale_single_generator_criterion_gaussian_theta_transformations_3

theorem algebraic_independence_for_even_level (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : algebraic_independence_property_gaussian_theta_transformations g M hM :=
  main_result_gaussian_theta_transformations_8 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null
    analyticity_implies_prime_ideal chain_to_transcendence_degree_gaussian_theta_transformations_3 theta_quasi_periodicity_main theta_deriv_indep
    homog_poly_span_dim prime_ideal_preserved_under_embedding_gaussian_theta_transformations_3 prime_ideal_equality_from_independence_gaussian_theta_transformations_3 theorem_a_implies_main_theorem_on_algebraic_independence
    algebraic_independence_when_g_zero g M hM h2

theorem range_membership_from_ae_constancy_at_even_level (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : range_membership_from_ae_constancy g M hM :=
  main_result_gaussian_theta_transformations_10 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null
    analyticity_implies_prime_ideal chain_to_transcendence_degree_gaussian_theta_transformations_3 theta_quasi_periodicity_main theta_deriv_indep
    homog_poly_span_dim prime_ideal_preserved_under_embedding_gaussian_theta_transformations_3 prime_ideal_equality_from_independence_gaussian_theta_transformations_3 theorem_a_implies_main_theorem_on_algebraic_independence
    algebraic_independence_when_g_zero main_implication_conjecture_gaussian_theta_transformations_2 prime_ideal_implies_algebraic_element
    g M hM h2

theorem twisted_period_equivalence_from_theta_properties
    (twisted_period_equiv : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → twisted_period_equivalence g M hM)
    (trace_congruence : matrix_trace_congruence_property) (theta_nonvanishing : theta_nonvanishing_gaussian_theta_transformations_4) (hInj : theta_proportional_implies_lattice_shift)
    (theta_deriv_indep : theta_derivatives_linearly_independent) (homog_vanishing : homogeneous_vanishing_N_ge_2) (h_zero_locus_line : theta_zero_locus_is_line)
    (h_chain_2_gauss : main_implication_chain_2_gaussian_theta_transformations) (h_theta_transform_4 : theta_transformation_under_symplectic) :
    ideal_containment_for_large_multiples_gaussian_theta_transformations_3 :=
  final_main_implication (main_theta_nonvanishing_implies_matrix_nonzero (main_implication_chain_4_result theta_nonvanishing))
    twisted_period_equiv
    (fun g => existence_of_level_m0_equivalence theta_modular_transformation_proportionality
      (theta_equivalence_periodic_chain homog_vanishing theta_nonvanishing h_zero_locus_line) (h_chain_2_gauss hInj theta_deriv_indep theta_nonvanishing)
      (theta_quasi_periodicity_implication_chain theta_quasi_periodicity_main hInj) periodic_differentiable_is_affine_main hInj
      (main_result_via_secondary_implication theta_quasi_periodicity_main theta_nonvanishing
        (functional_equation_from_differentiability_and_quasi_periodicity riemann_theta_function_differentiable theta_nonvanishing hInj
          theta_quasi_periodicity_main quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2))
      (conditional_congruence_from_theta_properties h_theta_transform_4 (main_implication_chain_4_result theta_nonvanishing)) g)
    trace_congruence (field_range_implies_ideal_map_comap field_range_fix_property_proof)

theorem algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_3 (theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations) (homog_poly_span_dim : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (ideal_containment_hyp : ideal_containment_for_large_multiples_gaussian_theta_transformations_3) : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2 :=
  main_result_gaussian_theta_transformations_9 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null
    analyticity_implies_prime_ideal chain_to_transcendence_degree_gaussian_theta_transformations_3 theta_quasi_periodicity_main theta_deriv_indep
    homog_poly_span_dim prime_ideal_preserved_under_embedding_gaussian_theta_transformations_3 prime_ideal_equality_from_independence_gaussian_theta_transformations_3 theorem_a_implies_main_theorem_on_algebraic_independence
    algebraic_independence_when_g_zero main_theorem_gaussian_theta_transformations_6 ideal_containment_hyp

theorem local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_5
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      unique_factorization_under_specialization g M hM ∧ generic_nonvanishing_condition_gaussian_theta_transformations g M hM) : local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2 :=
  main_implication_hypothesis_proof h

end bounded_height_framework.gaussian_theta_transformations
