module
public import Proofs.transcendence_variant_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

theorem main_result_full_hypotheses_gaussian_theta_transformations_2
    (h_main_thm4 : main_theorem_4_gaussian_theta_transformations) (h_main_thm2_theta : main_theorem_2_gaussian_theta_transformations)
    (h_main_thm3 : main_theorem_3_gaussian_theta_transformations) (main_theorem_1 : main_theorem_1_gaussian_theta_transformations)
    (h_main_theorem : main_theorem_5_2) (theta_symplectic : main_theorem_six_symplectic_theta)
    (inv_eq_hyp : main_theorem_seven_invariant_equality) (h_automorphic_approx : main_theorem_eight_automorphic_approximation)
    (h_theta_uniqueness : main_theorem_nine_theta_transformation_uniqueness) (vanishing_twisted : main_theorem_ten_vanishing_twisted_eval)
    (h_gaussian_implies : implies_gaussian_theta_transformations_3) (hBD : weighted_homogeneous_linear_independence_bound) (h_witness_70 : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3)
    (h_zero_locus_line : matrix_eigenvalue_homogeneous_prop) (h_two_congruence_lattice : two_congruence_implies_lattice_membership) (h_theta_affine : theta_equiv_is_affine)
    (h_theta_transformations_2 : theta_nonvanishing_gaussian_theta_transformations_5) (h_theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations)
    (h_vanishing_theta : homogeneous_vanishing_on_special_points_gaussian_theta_transformations) (h_ideal_containment : ideal_containment_for_large_multiples_gaussian_theta_transformations_3)
    (h_divisibility_threshold : eventually_divisible_by_threshold_gaussian_theta_transformations_3) :
    uniform_bound_for_main_property ∧
      ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM := by
  have h_zero_locus : zero_locus_membership_prop := ideal_generation_implies_zero_locus_membership (h_gaussian_implies hBD)
  have hχ : nonvanishing_on_divisible_level := nonvanishing_on_divisible_level_holds
  have h_frame_nonvanishing_2 : frame_nonvanishing_property_gaussian_theta_transformations_2 := frame_nonvanishing_property_holds
  have divisibility_prop : divisibility_nonvanishing_prop := gaussian_integral_divisibility_nonvanishing symplectic_action_well_definedness_instance
    (main_theorem_conjunction_assertion symplectic_action_well_definedness_instance positive_definite_integer_reduction_bound_gaussian_theta_transformations_3
      symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_3) theta_transform_conjecture_holds main_theorem_gaussian_theta_transformations_7
    poisson_summation_main
  have hprime : prime_ideal_condition := analyticity_implies_prime_ideal theta_function_analytic_on_univ
  have trans_degree_exact : transcendence_degree_exact := chain_to_transcendence_degree_gaussian_theta_transformations_3 theta_function_analytic_on_univ
    theta_quasi_periodicity_main h_theta_deriv_indep h_witness_70
  have h_congruence_lattice : even_congruence_implies_lattice_membership := trivial_congruence_lattice_implication h_two_congruence_lattice h_theta_transformations_2
  have implication_chain : nonvanishing_theta_coefficient := h_main_thm4 h_theta_transformations_2
  have affine_theta_formula : affine_theta_transform_formula := h_main_thm2_theta riemann_theta_function_differentiable h_theta_transformations_2 h_two_congruence_lattice
    theta_quasi_periodicity_main quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2
  have hJ2 : theta_equiv_implies_symplectic := h_main_thm3 theta_quasi_periodicity_main h_theta_transformations_2 affine_theta_formula
  have implies_euclidean_plane : eventual_theta_transitivity := main_theorem_1 h_vanishing_theta h_theta_transformations_2 h_zero_locus_line
  have hN2 : eventual_symplectic_relation := h_main_theorem theta_modular_transformation_proportionality implies_euclidean_plane h_theta_affine h_two_congruence_lattice hJ2
  have h_c_prime : existence_of_zprime_for_related_matrices := theta_symplectic hN2 theta_transformation_property_placeholder implication_chain
  have hU : ∀ g : ℕ, rational_matrix_uniqueness g := main_result_15 fourier_uniqueness_theorem
  obtain ⟨hdesc, gaussian_transformations⟩ := main_composite_theorem_gaussian_theta_transformations alternative_main_conclusion
    main_structural_result_proved main_convergence_prop_gaussian_theta_transformations_2 main_result_15
    galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_3 main_result_gaussian_theta_transformations_24
    (fun g M => main_result_gaussian_theta_transformations_17 (g := g) (M := M)) main_result_gaussian_theta_transformations_18
    fourier_uniqueness_theorem (fun g M => main_result_gaussian_theta_transformations_2 (g := g) (M := M))
    subfield_span_property_holds main_theorem_gaussian_theta_transformations_3 main_result_67
  have hconj : uniform_bound_for_main_property := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => base_case_twisted_period_equivalence_at_zero M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := vanishing_twisted h_zero_locus hχ finset_preservation_under_sigma_permutation h_theta_transformations_2 h_c_prime
      instance_gaussian_theta_transformations_6 g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h_derivation_kernel : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h_derivation_kernel
    exact main_implication_g_positive_gaussian_theta_transformations_3 scaling_invariance_of_vanishing_gaussian_theta_transformations_3 hprime trans_degree_exact
      prime_ideal_equality_from_independence_gaussian_theta_transformations_3 algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_3 g M hM hg h2 h_derivation_kernel
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (main_implication_vanishing_gaussian_theta_transformations_2 closure_under_ring_maps_and_twists_gaussian_theta_transformations_2 g M hM (hdesc g M)
          (gaussian_transformations g M hM)))
  have h_theta_unique : theta_transformation_uniqueness := h_theta_uniqueness h_congruence_lattice h_theta_transformations_2
  have h_theta_det : theta_transformation_determinant := main_result_under_hypotheses_gaussian_theta_transformations_2 h_theta_unique
    (uniform_bounded_theta_multiplier_implication
      (implication_chain_theta_main level_two_theta_multiplier_holds existence_theta_multiplier_determinant_gaussian_theta_transformations_2))
  have invariant_eq_proof : invariant_equality_conjecture := inv_eq_hyp hN2 theta_transformation_property_placeholder implication_chain
    h_theta_transformations_2 h_congruence_lattice (symplectic_theta_determinant_condition_gaussian_theta_transformations_2 h_theta_unique h_theta_det)
  have h_period_matrix_cont : period_matrix_continuity := condition_a_implies_b_main
    continuous_on_nonvanishing_set_holds
    (theta_nonvanishing_implies_compact_witness continuous_on_nonvanishing_set_holds
      theta_transformation_property_placeholder h_theta_transformations_2)
    (h_automorphic_approx hN2 h_congruence_lattice automorphic_form_convergence_main implication_chain)
  have h_invariant_conjecture : invariant_continuity_conjecture :=
    main_result_gaussian_theta_transformations_4 invariant_eq_proof main_theorem_gaussian_theta_transformations_7 h_zero_locus h_period_matrix_cont
  have h_construction_conjecture : geometric_construction_conjecture := main_chain_of_implications_gaussian_theta_transformations hχ
    ideal_primality_conjecture_holds (main_theorem_instance_gaussian_theta_transformations_5 h_frame_nonvanishing_2 divisibility_prop main_theorem_gaussian_theta_transformations_7)
    (period_continuity_implication_result h_zero_locus hχ h_period_matrix_cont)
    (main_result_93 main_theorem_gaussian_theta_transformations_13
      generic_finiteness_main_result fiber_cardinality_upper_semi_continuity_instance dimension_bound_from_local_parametrization_gaussian_theta_transformations_2
      generic_property_holds_almost_everywhere
      (prime_to_monic_implication_gaussian_theta_transformations_2 prime_ideal_transfer_unconditional
        (closed_to_monic_implication_gaussian_theta_transformations_2 closed_set_generic_injectivity_instance
          monic_zero_locus_separation_gaussian_theta_transformations_2))
      generic_separation_property_holds generic_membership_from_parametrization_gaussian_theta_transformations_2)
  have h_existence_4 : existence_with_coefficient_restriction := main_result_with_descent_concludes_existence
    main_reduction_step_holds main_result_conditional_gaussian_theta_transformations h_divisibility_threshold invariant_eq_proof h_invariant_conjecture h_construction_conjecture
    (hilbert_irreducibility_bound_implies_prop
      (polynomialization_implies_bound_gaussian_theta_transformations_3 main_continuous_root_polynomialization_holds))
    main_result_holds ideal_primality_conjecture_holds nonvanishing_of_sigma_function_gaussian_theta_transformations_2
    theta_function_analytic_on_univ main_theorem_gaussian_theta_transformations_9 hχ
    (fun g M => main_result_from_hypotheses_gaussian_theta_transformations (theta_main_result (g := g) (M := M))
      (main_result_gaussian_theta_transformations_16 g M) (hU g))
  have h_eval_identity : ∀ (g M : ℕ) (hM : 0 < M), automorphism_evaluation_identity g M hM := fun g M hM =>
    main_implication_vanishing_transfer g M hM
      (main_result_implication g M hM (theta_main_result (g := g) (M := M))
        (main_result_gaussian_theta_transformations_16 g M) (hU g) (galois_compatibility_property_unconditional g M hM))
  have hN := opaque_main_result_statement h_existence_4 h_eval_identity
    (is_gaussian_theta_transformations transcendence_basis_coefficient_realization_gaussian_theta_transformations_3)
    (final_reduction_chain_theorem (main_result_130 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null)
      jacobian_determinant_identity_gaussian_theta_transformations_2 theta_function_analytic_on_univ)
    (transcendence_degree_implies_basis_existence trans_degree_exact) h_ideal_containment nonvanishing_of_sigma_function_gaussian_theta_transformations_2 root_of_unity_in_embedding_range_gaussian_theta_transformations_2
    galois_embedding_factorization_gaussian_theta_transformations_2 embedding_extension_exists_gaussian_theta_transformations_2 divisibility_prop hχ instance_gaussian_theta_transformations_6
  exact ⟨hconj, hN⟩

theorem main_result_reduced_hypotheses_gaussian_theta_transformations (h_zero_locus_line : matrix_eigenvalue_homogeneous_prop)
    (h_weighted_bound_3 : weighted_homogeneous_independence_bound_gaussian_theta_transformations_3) (hCD : linear_independence_bound_prop)
    (h_two_congruence_lattice : two_congruence_implies_lattice_membership) (h_theta_affine : theta_equiv_is_affine)
    (h_theta_transformations_2 : theta_nonvanishing_gaussian_theta_transformations_5) (h_theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations)
    (h_vanishing_theta : homogeneous_vanishing_on_special_points_gaussian_theta_transformations) (h_ideal_containment : ideal_containment_for_large_multiples_gaussian_theta_transformations_3)
    (h_divisibility_threshold : eventually_divisible_by_threshold_gaussian_theta_transformations_3) :
    uniform_bound_for_main_property ∧
      ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM :=
  main_result_full_hypotheses_gaussian_theta_transformations_2 main_theorem_four_consequence main_theorem_49
    theta_equivalence_implies_symplectic main_theorem_1_holds
    main_theorem_five_gaussian_theta_transformations implies_gaussian_theta_transformations_5 main_theorem_7_holds
    main_theorem_8_proof main_theorem_nine_result
    main_result_105 weighted_homogeneous_bound_implies_ideal_generation
    (main_degree_bound_result_gaussian_theta_transformations h_weighted_bound_3 weighted_homogeneous_vanishing_gaussian_theta_transformations hCD) homogeneous_poly_span_dim_bound_gaussian_theta_transformations_2 h_zero_locus_line
    h_two_congruence_lattice h_theta_affine h_theta_transformations_2 h_theta_deriv_indep h_vanishing_theta h_ideal_containment h_divisibility_threshold

end bounded_height_framework.gaussian_theta_transformations
