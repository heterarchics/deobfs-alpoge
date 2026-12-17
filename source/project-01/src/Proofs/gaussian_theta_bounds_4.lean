import Proofs.effective_height_bound
import Proofs.length_bound_composition
import Proofs.level_function_height_bound
import Proofs.schur_complement_det
import Proofs.positive_definite_reduction
import Proofs.symplectic_complex_matrix
import Proofs.gaussian_theta_bounds_7
import Proofs.symplectic_matrix_id
import Proofs.gaussian_theta_summability
import Proofs.spectral_decay_closure
import Proofs.ideal_containment_growth
import Proofs.gaussian_sum_theta
import Proofs.galois_degree_bound
import Proofs.sum_bound_lemma
import Proofs.bounded_height_abelian_variety
import Proofs.theta_transform_bounds
import Proofs.busy_beaver_growth
import Proofs.gauss_sum_shift
import Proofs.eight_property_conjunction
import Proofs.theta_evaluation_bounds
import Proofs.divisible_rank_property
import Proofs.theta_ratio_linear_comb
import Proofs.rational_function_approximation

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

theorem coefficient_identity_gaussian_theta_transformations :
    good_sequence_condition_height_discriminant_degree_bounds (fun g => 4 * matrix_quadratic_forms_2.def_factorial_power_bound g) matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold matrix_quadratic_forms_2.def_factorial_power_bound; positivity, fun M hM hd => ?_⟩
  have hL : matrix_quadratic_forms_2.def_factorial_power_bound g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, matrix_quadratic_forms_2.lower_bound_for_even_M hL h₂,
    matrix_quadratic_forms_2.holds_for_divisible_M hM h₄, matrix_quadratic_forms_2.property_for_even_M hM h₂⟩

theorem positivity_and_divisibility (g : ℕ) :
    0 < matrix_quadratic_forms_2.conductivity_threshold g ∧ ∀ M : ℕ, 0 < M → matrix_quadratic_forms_2.conductivity_threshold g ∣ M →
      ideal_containment_property_gaussian_theta_transformations g M :=
  ⟨genus_is_positive g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (primitive_root_ideal_base_change hM hd hτ L i y hy hζ).ge⟩

theorem positive_sequence_symplectic_relation : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds capped_threshold_value :=
  three_hypotheses_imply_opaque_relation_a main_result_gaussian_theta_transformations_3 main_theorem_gaussian_theta_transformations_15
    opaque_main_result_gaussian_theta_transformations_3

theorem main_bound_conclusion_gaussian_theta_transformations {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (capped_threshold_value g) M)
    {preserves_valuation_approximation_height_chain : ℕ → ℕ} (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g))
    {has_unit_determinant_submatrix : ℕ → ℕ} (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g))
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding) :
    level_function_existence (explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a B
      (fun g => theta_bound_formula g (capped_threshold_value g)) preserves_valuation_approximation_height_chain has_unit_determinant_submatrix matrix_quadratic_forms_2.conductivity_threshold h_proximity) derivation_along_embedding :=
  level_function_existence_from_bounds matrix_quadratic_forms_2.conjunction_of_eight_properties.2.2.1 matrix_quadratic_forms_2.conjunction_of_eight_properties.2.2.2.2.2.1
    matrix_quadratic_forms_2.conjunction_of_eight_properties.2.2.2.2.1 theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities
    theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities hk hm
    (five_hypotheses_imply_opaque_relation_b main_result_gaussian_theta_transformations_3 main_theorem_gaussian_theta_transformations_15
      opaque_main_result_gaussian_theta_transformations_3 frame_nonvanishing_with_explicit_bound
      alias_divisibility_from_frame_bound)
    positive_sequence_symplectic_relation hB
    (fun g _ hM => main_result_spectral_decay_concrete g (capped_threshold_value g) (positive_sequence_symplectic_relation g).1 _ hM)
    contrapositive_vanishing_witt_vector hKs positivity_and_divisibility h_null_space_bound


noncomputable def scaled_bound_quantity_definition (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B preserves_valuation_approximation_height_chain has_unit_determinant_submatrix h_proximity : ℕ → ℕ) (g : ℕ) : ℕ :=
  explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a B
      (fun g => theta_bound_formula g (capped_threshold_value g)) preserves_valuation_approximation_height_chain has_unit_determinant_submatrix matrix_quadratic_forms_2.conductivity_threshold h_proximity g *
    (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g

noncomputable def decay_bound_coefficient (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem combined_bound_theorem {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (capped_threshold_value g) M)
    {preserves_valuation_approximation_height_chain : ℕ → ℕ} (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g))
    {has_unit_determinant_submatrix : ℕ → ℕ} (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g))
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding) :
    height_bound_with_primitive_root_gaussian_theta_transformations_3
        (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
          (scaled_bound_quantity_definition k m B preserves_valuation_approximation_height_chain has_unit_determinant_submatrix h_proximity g * scaled_bound_quantity_definition k m B preserves_valuation_approximation_height_chain has_unit_determinant_submatrix h_proximity g))
        (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
          ⌈counting_error_term derivation_along_embedding matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms decay_bound_coefficient g M d⌉₊) ∧
      existence_module_element_real_valued :=
  ⟨matrix_times_squared_length_bound bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.height_bound_with_constants_property
    (product_length_bound_property (main_bound_conclusion_gaussian_theta_transformations hk hm hB contrapositive_vanishing_witt_vector hKs h_null_space_bound)
      coefficient_identity_gaussian_theta_transformations (R := matrix_quadratic_forms_2.conductivity_threshold) genus_is_positive
      fun _ _ hM hd => auxiliary_growth_implies_range_membership hM hd),
    existence_module_element_real_valued_holds⟩

theorem main_lower_bound_with_general_params {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (capped_threshold_value g) M)
    {preserves_valuation_approximation_height_chain : ℕ → ℕ} (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g))
    {has_unit_determinant_submatrix : ℕ → ℕ} (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g))
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding) :
    full_bound_property (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
        ((explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a B
            (fun g => theta_bound_formula g (capped_threshold_value g)) preserves_valuation_approximation_height_chain has_unit_determinant_submatrix matrix_quadratic_forms_2.conductivity_threshold h_proximity g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g) *
          (explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a B
            (fun g => theta_bound_formula g (capped_threshold_value g)) preserves_valuation_approximation_height_chain has_unit_determinant_submatrix matrix_quadratic_forms_2.conductivity_threshold h_proximity g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g)))
      (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
        ⌈counting_error_term derivation_along_embedding matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms decay_bound_coefficient g M d⌉₊)
      explicit_degree_bound_height_discriminant_degree_bounds discriminant_error_term) :=
  full_bound_property_triple_product bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.height_bound_with_constants_property
    (main_bound_conclusion_gaussian_theta_transformations hk hm hB contrapositive_vanishing_witt_vector hKs h_null_space_bound) coefficient_identity_gaussian_theta_transformations genus_is_positive
    (fun _ _ hM hd => auxiliary_growth_implies_range_membership hM hd) matrix_quadratic_forms_2.degree_bound_explicit_formula_instance
    matrix_quadratic_forms_2.theta_ratio_linear_combination_property_proof matrix_quadratic_forms_2.rational_function_approximation_matrix_quadratic_forms_3 matrix_quadratic_forms_2.trivial_theorem_matrix_quadratic_forms
    existence_of_bounded_height_element_holds uniqueness_of_height_for_abelian_variety_holds

theorem specific_bound_via_linear_dim :
    log_height_bound_property_height_discriminant_degree_bounds (fun g n => 8 * bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results (8 * g) n)
      (fun g M d => discriminant_bound_number_field.power_tower_base (g + M + d))
      (explicit_height_bound_formula_height_discriminant_degree_bounds bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound
        (fun g M d => discriminant_bound_number_field.power_tower_base (g + M + d)) fun D _ => two_log_factorial D) :=
  scaled_matrix_bound_property bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.height_bound_with_constants_property
    matrix_quadratic_forms_2.bound_via_sum_gmd

theorem even_congruence_lattice_membership_consequence : even_congruence_implies_lattice_membership :=
  trivial_congruence_lattice_implication matrix_quadratic_forms_2.conjunction_of_eight_properties.2.2.2.2.2.1 theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities

theorem upper_and_lower_bound_with_general_params {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m)
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding) :
    height_bound_with_primitive_root_gaussian_theta_transformations_3
        (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
          (scaled_bound_quantity_definition k m ceiling_function_nat (fun _ => 4) (fun _ => 12) h_proximity g *
            scaled_bound_quantity_definition k m ceiling_function_nat (fun _ => 4) (fun _ => 12) h_proximity g))
        (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
          ⌈counting_error_term derivation_along_embedding matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms decay_bound_coefficient g M d⌉₊) ∧
      existence_module_element_real_valued :=
  combined_bound_theorem hk hm (B := ceiling_function_nat) bounded_ceiling_implies_nonvanishing
    four_case_theta_transform_verification
    (twelve_case_automorphy_determinant_verification even_congruence_lattice_membership_consequence theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities) h_null_space_bound

theorem main_lower_bound_with_fixed_constants {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m)
    {h_proximity : ℕ → ℕ} {derivation_along_embedding : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity derivation_along_embedding) :
    full_bound_property (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
        ((explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12)
            matrix_quadratic_forms_2.conductivity_threshold h_proximity g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g) *
          (explicit_bound_formula_height_discriminant_degree_bounds k m frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12)
            matrix_quadratic_forms_2.conductivity_threshold h_proximity g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g)))
      (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
        ⌈counting_error_term derivation_along_embedding matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms decay_bound_coefficient g M d⌉₊)
      explicit_degree_bound_height_discriminant_degree_bounds discriminant_error_term) :=
  main_lower_bound_with_general_params hk hm (B := ceiling_function_nat)
    bounded_ceiling_implies_nonvanishing four_case_theta_transform_verification
    (twelve_case_automorphy_determinant_verification even_congruence_lattice_membership_consequence theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities) h_null_space_bound

theorem upper_and_lower_bound_with_fixed_constants :
    height_bound_with_primitive_root_gaussian_theta_transformations_3
        (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
          (scaled_bound_quantity_definition matrix_quadratic_forms_2.g_function_bound matrix_quadratic_forms_2.product_nk ceiling_function_nat
              (fun _ => 4) (fun _ => 12) matrix_quadratic_forms_2.four_times_factorial_power_bound g *
            scaled_bound_quantity_definition matrix_quadratic_forms_2.g_function_bound matrix_quadratic_forms_2.product_nk ceiling_function_nat
              (fun _ => 4) (fun _ => 12) matrix_quadratic_forms_2.four_times_factorial_power_bound g))
        (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
          ⌈counting_error_term matrix_quadratic_forms_2.factorial_of_bound matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms
            decay_bound_coefficient g M d⌉₊) ∧
      existence_module_element_real_valued :=
  upper_and_lower_bound_with_general_params matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.1 matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.1
    matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.2

theorem main_lower_bound_with_fixed_constants_v2 :
    full_bound_property (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.pair_function_degree_bound_effective_height_bound_results g n *
        ((explicit_bound_formula_height_discriminant_degree_bounds matrix_quadratic_forms_2.g_function_bound matrix_quadratic_forms_2.product_nk
            frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12)
            matrix_quadratic_forms_2.conductivity_threshold matrix_quadratic_forms_2.four_times_factorial_power_bound g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g) *
          (explicit_bound_formula_height_discriminant_degree_bounds matrix_quadratic_forms_2.g_function_bound matrix_quadratic_forms_2.product_nk
            frame_nat_bound_a ceiling_function_nat
            (fun g => theta_bound_formula g (capped_threshold_value g)) (fun _ => 4) (fun _ => 12)
            matrix_quadratic_forms_2.conductivity_threshold matrix_quadratic_forms_2.four_times_factorial_power_bound g *
            (4 * matrix_quadratic_forms_2.def_factorial_power_bound g) * matrix_quadratic_forms_2.conductivity_threshold g)))
      (fun g n M d => bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.four_arg_composite_growth_bound g n M d +
        ⌈counting_error_term matrix_quadratic_forms_2.factorial_of_bound matrix_quadratic_forms_2.tower_bound_explicit_matrix_quadratic_forms
          decay_bound_coefficient g M d⌉₊)
      explicit_degree_bound_height_discriminant_degree_bounds discriminant_error_term) :=
  main_lower_bound_with_fixed_constants matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.1 matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.1
    matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.2

end bounded_height_framework_2.gaussian_theta_transformations

