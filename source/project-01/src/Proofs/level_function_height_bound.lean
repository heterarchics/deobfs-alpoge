module
public import Proofs.gaussian_theta_scaling_3
public import Proofs.theta_function_transformations_2
public import Proofs.theta_transformation_laws_2
public import Proofs.theta_transformation
public import Proofs.homogeneous_symplectic_invariance
public import Proofs.jacobian_theta_differentiability
public import Proofs.theta_function_transformations
public import Proofs.gaussian_theta_evaluation_2
public import Proofs.gaussian_theta_transformations_12
public import Proofs.triple_bound_convergence
public import Proofs.double_lcm_bound
public import Proofs.gaussian_theta_implication
public import Proofs.poly_eval_homomorphism
public import Proofs.parametric_zero_locus
public import Proofs.gaussian_theta_invertibility
public import Proofs.symmetric_matrix_decomposition
public import Proofs.eisenstein_convergence
public import Proofs.symplectic_theta_bounds
public import Proofs.weighted_poly_fin2_map
public import Proofs.gaussian_theta_transform_4
public import Proofs.weighted_homogeneous_vanishing_6
public import Proofs.divisibility_height_bound_3
public import Proofs.length_bound_composition

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open bounded_height_framework_2.gaussian_theta_transformations

theorem level_function_existence_from_bounds
    (hBD : weighted_homogeneous_linear_independence_bound) (h_two_congruence_lattice : two_congruence_implies_lattice_membership) (h_theta_affine : theta_equiv_is_affine)
    (h_theta_transformations_2 : theta_nonvanishing_gaussian_theta_transformations_5) (h_theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations)
    {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {morphism_data_spectral_diophantine_framework : ℕ → ℕ}
    (spectral_diophantine_witness : ∀ g, 0 < morphism_data_spectral_diophantine_framework g ∧ ∀ M : ℕ, 0 < M → morphism_data_spectral_diophantine_framework g ∣ M → frame_existence_height_discriminant_degree_bounds g M)
    {c : ℕ → ℝ} (hc : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → uniform_bound_and_exponential_decay g (c g) M) {preserves_valuation_approximation_height_chain : ℕ → ℕ}
    (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g)) {has_unit_determinant_submatrix : ℕ → ℕ}
    (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g)) {ge_pow_two : ℕ → ℕ}
    (h_covering_condition : ∀ g, 0 < ge_pow_two g ∧ ∀ M : ℕ, 0 < M → ge_pow_two g ∣ M → ideal_containment_property_gaussian_theta_transformations g M)
    {h_proximity : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity D) :
    level_function_existence (explicit_bound_formula_height_discriminant_degree_bounds k m morphism_data_spectral_diophantine_framework B B' preserves_valuation_approximation_height_chain has_unit_determinant_submatrix ge_pow_two h_proximity) D :=
  main_divisibility_theorem_height_discriminant_degree_bounds base_divisibility_condition_instance
    triple_product_divisibility_holds double_product_divisibility_main
    doubling_map_symplectic_property divisibility_implies_order_relation_preservation
    main_theorem_statement_gaussian_theta_transformations_4 main_theorem_gaussian_theta_transformations_5 combined_properties_implication_result
    main_theorem_gaussian_theta_transformations_14 triple_bound_convergence_main lcm_bound_satisfies_property_gaussian_theta_transformations
    main_implication_instance_gaussian_theta_transformations divisibility_implication_chain_holds regularity_implies_property_gaussian_theta_transformations
    main_result_gaussian_theta_transformations_15 conjecture_a_theorem
    eisenstein_series_convergence_placeholder main_theorem_instance_gaussian_theta_transformations_4
    main_result_gaussian_theta_transformations_7 secondary_implication_result_gaussian_theta_transformations
    denominator_implication_public
    hBD h_two_congruence_lattice h_theta_affine h_theta_transformations_2 h_theta_deriv_indep hk hm spectral_diophantine_witness hc hB hB' contrapositive_vanishing_witt_vector hKs h_covering_condition h_null_space_bound

theorem height_bound_with_density_constants {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : height_bound_with_constants M₁ C₁)
    (hBD : weighted_homogeneous_linear_independence_bound) (h_two_congruence_lattice : two_congruence_implies_lattice_membership) (h_theta_affine : theta_equiv_is_affine)
    (h_theta_transformations_2 : theta_nonvanishing_gaussian_theta_transformations_5) (h_theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations)
    {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {morphism_data_spectral_diophantine_framework : ℕ → ℕ}
    (spectral_diophantine_witness : ∀ g, 0 < morphism_data_spectral_diophantine_framework g ∧ ∀ M : ℕ, 0 < M → morphism_data_spectral_diophantine_framework g ∣ M → frame_existence_height_discriminant_degree_bounds g M)
    {c : ℕ → ℝ} (hc : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → uniform_bound_and_exponential_decay g (c g) M) {preserves_valuation_approximation_height_chain : ℕ → ℕ}
    (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g)) {has_unit_determinant_submatrix : ℕ → ℕ}
    (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g)) {ge_pow_two : ℕ → ℕ}
    (h_covering_condition : ∀ g, 0 < ge_pow_two g ∧ ∀ M : ℕ, 0 < M → ge_pow_two g ∣ M → ideal_containment_property_gaussian_theta_transformations g M)
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : good_sequence_condition_height_discriminant_degree_bounds L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → range_membership_from_ae_constancy g M hM)
    {is_eigenform_under_fixing_subgroup : ℕ → ℕ → ℕ → ℕ} (hD : galois_extension_degree_bound is_eigenform_under_fixing_subgroup) (hb : theta_ratio_linear_combination_property)
    (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2) (homog_vanishing : dense_preimage_property) :
    height_bound_with_density (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => M₁ g n * ((explicit_bound_formula_height_discriminant_degree_bounds k m morphism_data_spectral_diophantine_framework B B' preserves_valuation_approximation_height_chain has_unit_determinant_submatrix ge_pow_two h_proximity g * L₂ g * R g) *
        (explicit_bound_formula_height_discriminant_degree_bounds k m morphism_data_spectral_diophantine_framework B B' preserves_valuation_approximation_height_chain has_unit_determinant_submatrix ge_pow_two h_proximity g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈counting_error_term derivation_along_embedding δ b g M d⌉₊) is_eigenform_under_fixing_subgroup discriminant_error_term) :=
  main_composition_triple_product hθ
    (level_function_existence_from_bounds hBD h_two_congruence_lattice h_theta_affine h_theta_transformations_2 h_theta_deriv_indep hk hm spectral_diophantine_witness hc hB hB' contrapositive_vanishing_witt_vector hKs h_covering_condition
      h_null_space_bound)
    hT hR hC hD hb hgen homog_vanishing

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
