module
public import Proofs.cone_diophantine_bound
public import Proofs.height_power_basis_coefficient
public import Proofs.infinite_place_embedding_3
public import Proofs.minkowski_integral_bounds
public import Proofs.computable_growth_bound_2
public import Proofs.bounded_poly_nonvanishing
public import Proofs.mahler_measure_coeff_bound
public import Proofs.mv_poly_eval_homomorphism
public import Proofs.primrec_quadratic_fns
public import Proofs.height_embedding_bounds_2
public import Proofs.log_height_coefficient_bounds
public import Proofs.computable_growth_bounds
public import Proofs.height_log_bounds_2
public import Proofs.filtration_height_bounds
public import Proofs.monic_root_norm_bound
public import Proofs.primitive_element_minkowski
public import Proofs.gaussian_theta_resultants
public import Proofs.log_height_bounds_5
public import Proofs.computable_function_lemmas
public import Proofs.multivariate_poly_evaluation
public import Proofs.dimension_bound_computable
public import Proofs.log_height_bounds_6
public import Proofs.log_height_denominator
public import Proofs.minkowski_scaling_escape
public import Proofs.canonical_decode_computability
public import Proofs.computable_gaussian_bounds
public import Proofs.poly_eval_coeff_identities
public import Proofs.resultant_eval_commute
public import Proofs.pigeonhole_polynomial_bound
public import Proofs.localized_polynomial_evaluation
public import Proofs.iterated_exponential_bounds_2
public import Proofs.elimination_height_bounds
public import Proofs.dependent_variable_degree
public import Proofs.weighted_homogeneous_scaling_3
public import Proofs.height_computation_bound
public import Proofs.absolute_value_height_bound
public import Proofs.effective_nullstellensatz_12
public import Proofs.effective_nullstellensatz_13
public import Proofs.gaussian_theta_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem main_result_159 : exists_computable_height_bound_gaussian_theta_transformations :=
  conjecture_d_holds main_theorem_gaussian_theta_transformations_2
    (main_result_computable_bound exists_computable_growth_instance exists_computable_growth_with_height_control
      computable_growth_auxiliary_bound_public exists_computable_growth_cone_extension_gaussian_theta_transformations_2 computable_growth_exists)
    (main_result_implies_computable_bound computable_growth_separated_element_exists exists_computable_growth_minpoly_height_gaussian_theta_transformations_3)
    (main_theorem_computable_bound exists_computable_growth_minpoly_height_gaussian_theta_transformations_3)
    (main_result_157 computable_pair_satisfying_condition_exists exists_computable_growth_main
      main_result_exists_computable_growth exists_computable_growth_cone_extension_gaussian_theta_transformations_2 computable_growth_exists)
    (conjecture_a_instance computable_growth_separated_element_exists exists_computable_growth_minpoly_height_gaussian_theta_transformations_3)
    (main_theorem_conjecture_b_holds exists_computable_growth_minpoly_height_gaussian_theta_transformations_3) rational_bezout_existence_holds
    (conjecture_c_proof exists_computable_growth_minpoly_height_gaussian_theta_transformations_3) exists_computable_bound_two_args_v2_gaussian_theta_transformations_3
    polynomial_vanishing_nonvanishing_theorem

theorem effective_existence_result : effective_existence :=
  effective_nullstellensatz_implication_gaussian_theta_transformations_2 (main_result_via_main_implication evaluation_homomorphism_property_holds)
    germ_bound_existence (main_computability_result_gaussian_theta_transformations zmodq_polynomial_computability)

theorem computable_B_implies_p_adic_bound (B : ℕ → ℕ) (hB : Computable B) (hC : bounded_height_framework_2.finite_type_bound_property B) :
    p_adic_bound_existence :=
  opaque_main_result_gaussian_theta_transformations_2
    (main_result_15 B hB hC computable_p_adic_elimination_germ_instance computable_effective_nullstellensatz_gaussian_theta_transformations_3)
    effective_existence_result

theorem computable_B_implies_computable_bound (B : ℕ → ℕ) (hB : Computable B) (hC : bounded_height_framework_2.finite_type_bound_property B) :
    exists_computable_bound_gaussian_theta_transformations :=
  conjecture_e_holds (computable_B_implies_p_adic_bound B hB hC) equivalence_of_vanishing_conditions
    computable_degree_bound_exists_gaussian_theta_transformations root_factorization_over_alg_closed_field exists_computable_witt_bound_gaussian_theta_transformations_3
    witt_vector_evaluation_coincidence_main witt_vector_nonvanishing_gaussian_theta_transformations_3 cone_admissibility_from_vanishing_gaussian_theta_transformations_2
    main_result_159 cone_bound_transfer_holds main_theorem_gaussian_theta_transformations_2

theorem exists_computable_M0_and_C (B : ℕ → ℕ) (hB : Computable B) (hC : bounded_height_framework_2.finite_type_bound_property B)
    (hθ : computable_cone_existence) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ uniform_height_bound_fixed_g M₀ C :=
  main_result_168 hθ (computable_B_implies_computable_bound B hB hC) exists_computable_growth_cone_frame_gaussian_theta_transformations_2
    spans_equal_under_embedding_gaussian_theta_transformations_3

theorem composition_effective_height_bound (B : ℕ → ℕ) (hB : Computable B) (hC : bounded_height_framework_2.finite_type_bound_property B)
    (hθ : computable_cone_existence) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (h_computable_15 : Computable₂ M₁) (c1_computable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computable_m2 : Computable M₂) (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂)
    (hd : genus2_frame_multiplicativity_gaussian_theta_transformations_3) : effective_height_bound_exists_gaussian_theta_transformations := by
  obtain ⟨m0_exists, C₈, computable_m0_bound, computable_bound, h₈⟩ := exists_computable_M0_and_C B hB hC hθ
  exact final_computability h_computable_15 c1_computable computable_m2 computable_m0_bound computable_bound h₁ h₂ h₈ hd

end bounded_height_framework_2.gaussian_theta_transformations
