module
public import Proofs.gaussian_theta_main_result_2
public import Proofs.ereal_cancel_existence
public import Proofs.norm_sq_density
public import Proofs.complex_norm_triple_chain
public import Proofs.homogeneous_ratio
public import Proofs.automorphism_extension_lift
public import Proofs.galois_descent_automorphism
public import Proofs.tensor_product_alg_hom
public import Proofs.change_of_variables_bound
public import Proofs.witt_filtration_compat
public import Proofs.smul_vector_compat
public import Proofs.transcendence_degree_transfer
public import Proofs.gaussian_theta_scaling_4
public import Proofs.eval_hom_zero_iff
public import Proofs.ring_equiv_subalgebra_comap
public import Proofs.twisted_poly_eval_kernel_2
public import Proofs.trivial_proposition
public import Proofs.affine_map_finite_measure
public import Proofs.complex_lattice_covering
public import Proofs.scalar_proportionality_determinant
public import Proofs.trivial_transcendence_data
public import Proofs.ereal_log_height_scaling
public import Proofs.fractional_ideal_automorphism
public import Proofs.height_uniqueness_chain
public import Proofs.norm_sq_scalar_prereqs
public import Proofs.height_proportionality_equality
public import Proofs.transcendence_basis_module
public import Proofs.theta_series_vanishing
public import Proofs.eval_ideal_kernel
public import Proofs.gaussian_sum_periodicity
public import Proofs.twisted_poly_eval_kernel
public import Proofs.gaussian_summability_theta_4
public import Proofs.twisted_poly_evaluation_2
public import Proofs.gauss_summability_theta
public import Proofs.real_complex_lattice_map
public import Proofs.transcendence_omega_basis
public import Proofs.meromorphic_integral_bound
public import Proofs.ring_hom_extension_2
public import Proofs.canonical_heights_scalar
public import Proofs.kahler_exterior_power_map
public import Proofs.poly_zero_set_measure
public import Proofs.theta_series_nonvanishing
public import Proofs.gaussian_theta_homogeneous
public import Proofs.ereal_tsum_finite
public import Proofs.tensor_lift_injectivity
public import Proofs.embedding_degree_scaling
public import Proofs.local_height_bounds
public import Proofs.ramification_fundamental_identity_2
public import Proofs.domain_integrality
public import Proofs.gaussian_theta_roots
public import Proofs.field_embedding_extension
public import Proofs.equivariant_permutation_injectivity
public import Proofs.gaussian_theta_transformations_3
public import Proofs.period_matrix_simplification

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem constant_density_height_formula_property : constant_density_height_formula :=
  main_result_constant_density_prerequisites shifted_box_has_finite_measure change_of_variables_bound_holds
    (trivial_proposition_holds_unconditionally lattice_cover_condition_holds periodicity_up_to_scalar_holds)
    module_element_extension_exists (main_result_prop_c_implies_prop_d zero_set_of_nonzero_polynomial_has_measure_zero)

theorem nondegenerate_implies_constant_property : nondegenerate_implies_constant :=
  analytic_chain_implies_constant holomorphic_division_lemma_result_gaussian_theta_transformations meromorphic_representation_with_periodicity_gaussian_theta_transformations_3

theorem conclusion_gaussian_theta_transformations_2
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) : existence_module_element_divisibility :=
  main_result_full_hypotheses_gaussian_theta_transformations_3 hNF twisted_period_cond hIn h_span_ideal homogeneous_component_in_ideal_gaussian_theta_transformations_3
    zero_monomial_not_in_ideal_gaussian_theta_transformations_2 galois_embedding_factorization_gaussian_theta_transformations_2 embedding_extension_exists_gaussian_theta_transformations_2 equivariant_permutation_exists_gaussian_theta_transformations_3
    instance_gaussian_theta_transformations_6 constant_twisted_jacobian_determinant_bound shifted_box_has_finite_measure
    trivial_reflexive_eq main_implication_kernel_span_transfer
    trivial_nonvanishing_scalar_instance module_element_extension_exists
    (main_result_step_six_hypotheses shifted_box_has_finite_measure change_of_variables_bound_holds
      lattice_cover_condition_holds periodicity_up_to_scalar_holds main_implication_prop_instance
      triple_implication_chain_gaussian_theta_transformations)
    existence_nonzero_degree_zero_element

theorem conclusion_gaussian_theta_transformations_3
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (hNB : uniform_bound_and_finite_support)
    (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2) : existence_module_element_real_valued :=
  module_element_existence_from_height_and_real_valued (conclusion_gaussian_theta_transformations_2 hNF twisted_period_cond hIn h_span_ideal)
    (bounded_real_part_from_hypotheses hNB real_valued_module bounded_real_part_sufficient_gaussian_theta_transformations_3)

theorem conclusion_gaussian_theta_transformations_4
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) : existence_of_diagonalizing_transform :=
  main_result_conjunction_gaussian_theta_transformations twisted_period_cond hIn h_span_ideal
    (main_result_gaussian_theta_transformations_23 homogeneous_component_in_ideal_gaussian_theta_transformations_3 zero_monomial_not_in_ideal_gaussian_theta_transformations_2)
    galois_embedding_factorization_gaussian_theta_transformations_2 embedding_extension_exists_gaussian_theta_transformations_2 equivariant_permutation_exists_gaussian_theta_transformations_3 instance_gaussian_theta_transformations_6
    trivial_reflexive_eq main_implication_kernel_span_transfer

theorem conclusion_gaussian_theta_transformations_5
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) : proportionality_of_height_satisfying_vectors :=
  conjunction_of_proportionality_prerequisites_holds (main_result_transcendence_omega multiplicativity_of_twisted_jacobian_determinant
    nondegenerate_implies_constant_property) hNF hIn instance_gaussian_theta_transformations_6 period_matrix_identity_simplification_gaussian_theta_transformations_3

theorem conclusion_gaussian_theta_transformations_6
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (hNB : uniform_bound_and_finite_support)
    (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2) (formally_smooth_6 : smul_finite_val_shift) : uniqueness_of_height_under_specialization :=
  main_implication_chain_conclusion_gaussian_theta_transformations_3 (conclusion_gaussian_theta_transformations_5 hNF hIn) hNB real_valued_module formally_smooth_6
    (height_equality_from_proportionality_main (conclusion_gaussian_theta_transformations_4 twisted_period_cond hIn h_span_ideal) multiplicativity_of_twisted_jacobian_determinant
      main_result_33 nondegenerate_implies_constant_property zero_monomial_not_in_ideal_gaussian_theta_transformations_2
      constant_density_height_formula_property)
    smul_vector_compatibility_gaussian_theta_transformations_3 main_result_136 main_result_holds_2

theorem conclusion_gaussian_theta_transformations_7
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (hNB : uniform_bound_and_finite_support)
    (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2) (formally_smooth_6 : smul_finite_val_shift) (h_val_bound_13 : main_existence_statement_gaussian_theta_transformations_2)
    (h_mem_t_3 : main_conclusion_statement_gaussian_theta_transformations) (closed_under_d : algebraic_independence_transfer_gaussian_theta_transformations_2) :
    existence_of_bounded_height_element :=
  main_existence_with_11_hypotheses h_val_bound_13 h_mem_t_3 closed_under_d (conclusion_gaussian_theta_transformations_3 hNF twisted_period_cond hIn h_span_ideal hNB real_valued_module)
    (conclusion_gaussian_theta_transformations_6 hNF twisted_period_cond hIn h_span_ideal hNB real_valued_module formally_smooth_6) (conclusion_gaussian_theta_transformations_5 hNF hIn)
    (scalar_preservation_prerequisites_instance (conclusion_gaussian_theta_transformations_4 twisted_period_cond hIn h_span_ideal)
      multiplicativity_of_twisted_jacobian_determinant main_result_33 nondegenerate_implies_constant_property
      zero_monomial_not_in_ideal_gaussian_theta_transformations_2 constant_density_height_formula_property)
    (main_theorem_conjunction_of_height_prerequisites main_result_gaussian_theta_transformations_25
      (alias_galois_descent_chain extension_lift_property_holds fixed_points_in_range_holds)
      coordinate_preservation_main_result vector_proportionality_property scalar_relation_preservation_main_result)
    nonempty_transfer_across_extension_gaussian_theta_transformations_3
    (height_scaling_conjunction_main_result local_factor_scaling_theorem
      height_one_spectrum_fundamental_identity_gaussian_theta_transformations embedding_sum_scaling_holds)
    integrality_range_property_theorem

theorem conclusion_gaussian_theta_transformations_8
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (hNB : uniform_bound_and_finite_support)
    (real_valued_module : nonvanishing_gradient_proposition_gaussian_theta_transformations_2) (formally_smooth_6 : smul_finite_val_shift) (h_val_bound_13 : main_existence_statement_gaussian_theta_transformations_2)
    (h_mem_t_3 : main_conclusion_statement_gaussian_theta_transformations) (closed_under_d : algebraic_independence_transfer_gaussian_theta_transformations_2) :
    uniqueness_of_height_for_abelian_variety :=
  main_existence_with_7_hypotheses h_val_bound_13 h_mem_t_3 closed_under_d (conclusion_gaussian_theta_transformations_6 hNF twisted_period_cond hIn h_span_ideal hNB real_valued_module formally_smooth_6)
    main_result_gaussian_theta_transformations_25
    (height_scaling_conjunction_main_result local_factor_scaling_theorem
      height_one_spectrum_fundamental_identity_gaussian_theta_transformations embedding_sum_scaling_holds)
    integrality_range_property_theorem

end bounded_height_framework_2.gaussian_theta_transformations
