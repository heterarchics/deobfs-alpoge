module
public import Proofs.nullstellensatz_degree
public import Proofs.jacobi_degree_bound
public import Proofs.filtration_monotone_schmidt_bound
public import Proofs.mv_poly_rename_derivative
public import Proofs.gaussian_theta_height_bounds
public import Proofs.digit_valuation_bound
public import Proofs.pigeonhole_polynomial_bounds
public import Proofs.cone_bounded_height
public import Proofs.abs_val_poly_eval_bound
public import Proofs.cone_height_bounds_2
public import Proofs.minkowski_integral_bound
public import Proofs.number_field_scaling
public import Proofs.primitive_element_height
public import Proofs.infinite_place_embedding
public import Proofs.height_bound_coefficients
public import Proofs.integral_root_norm_bound
public import Proofs.mahler_measure_coefficient_bounds
public import Proofs.height_bounds_number_field
public import Proofs.weighted_homogeneous_scaling
public import Proofs.dependent_variable_degree_bound
public import Proofs.resultant_discriminant
public import Proofs.cone_height_division
public import Proofs.height_bounds_number_fields
public import Proofs.height_log_bounds
public import Proofs.cone_approximation
public import Proofs.denominator_valuation_bounds
public import Proofs.log_height_rational_bounds
public import Proofs.log_height_norm_bounds
public import Proofs.height_lower_bound_number_field
public import Proofs.cone_logarithmic_bounds
public import Proofs.elimination_quotient_pderiv
public import Proofs.localized_polynomial_evaluation
public import Proofs.iterated_exponential_bounds
public import Proofs.poly_eval_coeff_identities
public import Proofs.resultant_eval_commute
public import Proofs.bounded_poly_nonvanishing
public import Proofs.smooth_part_bezout
public import Proofs.cocycle_minpoly_evaluation
public import Proofs.weighted_homogeneous_scaling_3
public import Proofs.effective_nullstellensatz_6
public import Proofs.computable_height_bound
public import Proofs.gaussian_theta_bounds
public import Proofs.bound_exponent_definitions

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

def aux_degree_linear (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def aux_degree_quadratic (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def aux_bound_composition (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  auxiliary_j_bound B (bound_T_k (aux_degree_linear G))
    (bound_TC_k (aux_degree_linear G) (aux_degree_quadratic G))
    (fun _ _ => 0) expr_i (fun _ => 0) expr_j

def aux_bound_combined (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  iterated_bound_formula (composite_bound_formula_gaussian_theta_transformations G₁ G₂ (aux_degree_linear G))
    (aux_bound_composition B G)

def aux_bound_nested (N _n a a' : ℕ) : ℕ :=
  iterated_max_bound bound_exponent_main
    (diophantine_complexity_bound.bound expr_b bound_shifted_quadratic
      expr_c expr_d bound_double_quadratic)
    (expr_l_with_opaque_bh expr_e expr_f)
    (fun N => bound_expr_c_N (expr_f N) N) bound_factorial_power_gaussian_theta_transformations
    (fun N => full_bound_N_m_p_b_r N (expr_a N) (bound_triple_shifted_quadratic N)
      (bounding_function_definition N) (bound_double_quadratic N))
    (f_bound_expr expr_f)
    (fun N => pair_polynomial_expr (N, expr_f N))
    (fun N _ => fc_bound_expr expr_f N) cubic_c0_expression N a a'

def aux_bound_full (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  nested_complexity_expression (aux_bound_combined B G G₁ G₂) auxiliary_bound_function_gaussian_theta_transformations
    expr_k_with_opaque_g (fun _ _ => 0) (fun n => 2 * (n + 1)) aux_bound_nested
    bound_exponent_main

theorem computability_of_aux_bound :
    height_bound_with_specialization (fun n => 2 * (n + 1)) aux_bound_nested :=
  main_result_complex_convergence_under_hypotheses _ _ _ _ _ _ _ _ _ _ height_bound_property_holds_gaussian_theta_transformations
    (main_result_126 _ _ _ _ _ primitive_element_with_separation_main
      main_result_integral_scaling main_theorem_28
      main_theorem_prop_f discriminant_bound_double_quadratic_result)
    (prop_m_holds_gaussian_theta_transformations _ _ prop_g_holds_gaussian_theta_transformations
      minpoly_coefficient_height_bound_instance)
    (main_result_41 _ minpoly_coefficient_height_bound_instance)
    (refined_division_data_bound_gaussian_theta_transformations_3 _ _ _ _ _ _ primitive_element_index_bound_main
      opaque_main_prop_b_integral_scaling bounding_function_satisfies_bezout_height_bound main_theorem_prop_f
      discriminant_bound_double_quadratic_result)
    (separated_element_coefficient_bound_implies_auxiliary_bound _ _ prop_g_holds_gaussian_theta_transformations
      minpoly_coefficient_height_bound_instance)
    (shifted_sequence_property_gaussian_theta_transformations _ minpoly_coefficient_height_bound_instance) rational_bezout_existence_holds
    (pairwise_composition_property_main _ minpoly_coefficient_height_bound_instance) auxiliary_log_inequality_holds
    polynomial_vanishing_nonvanishing_theorem

theorem bound_satisfies_property {B G G₁ G₂ : ℕ → ℕ} (hB : bounded_height_framework.finite_type_bound_property B)
    (hS : bounded_height_framework.bounded_integral_presentation.bounded_ideal_membership_degree G) (rational_integral_bound : bounded_height_framework.bounded_integral_presentation.rational_solvability_integral_bound G₂)
    (h_bound_22 : bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁) :
    p_adic_bound_property (aux_bound_combined B G G₁ G₂) := by
  have hM := nullstellensatz_degree_bound_from_growth main_result_placeholder_gaussian_theta_transformations_4 G hS
  have left_kernel_of_one_minus_eps := modular_from_nullstellensatz_main _ _ hM
  have hL := main_schmidt_subspace_bound B _ _ _ _ _ _ hB left_kernel_of_one_minus_eps effective_nullstellensatz_condition_result
  have hT := bounded_ideal_membership_from_growth_gaussian_theta_transformations_3 G₁ G₂ _ _ h_bound_22 diophantine_solution_existence_main hM rational_integral_bound
  exact bounded_property_from_ideal_membership_alias _ _ hT hL

theorem full_bound_satisfies_property {B G G₁ G₂ : ℕ → ℕ} (hB : bounded_height_framework.finite_type_bound_property B)
    (hS : bounded_height_framework.bounded_integral_presentation.bounded_ideal_membership_degree G) (rational_integral_bound : bounded_height_framework.bounded_integral_presentation.rational_solvability_integral_bound G₂)
    (h_bound_22 : bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁) :
    computable_bound_property_gaussian_theta_transformations (aux_bound_full B G G₁ G₂) :=
  main_theorem_38 _ _ _ _ _ _ _ (bound_satisfies_property hB hS rational_integral_bound h_bound_22)
    equivalence_of_vanishing_conditions auxiliary_bound_satisfies_degree_property root_factorization_over_alg_closed_field
    witt_vector_existence_applied witt_vector_evaluation_coincidence_main
    witt_vector_nonvanishing_gaussian_theta_transformations_3 cone_admissibility_from_vanishing_gaussian_theta_transformations_2 computability_of_aux_bound
    cone_bound_transfer_holds height_bound_property_holds_gaussian_theta_transformations

theorem bound_with_theta_property {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : bounded_height_framework.finite_type_bound_property B)
    (hS : bounded_height_framework.bounded_integral_presentation.bounded_ideal_membership_degree G) (rational_integral_bound : bounded_height_framework.bounded_integral_presentation.rational_solvability_integral_bound G₂)
    (h_bound_22 : bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁) (hθ : cone_existence_property_gaussian_theta_transformations_2 G' M₀) :
    uniform_height_bound_fixed_g M₀ (scaled_cone_bound G' expr_g
      (aux_bound_full B G G₁ G₂)) :=
  bounded_property_from_cone_gaussian_theta_transformations_2 _ _ _ _ hθ (full_bound_satisfies_property hB hS rational_integral_bound h_bound_22)
    cone_frame_transfer_proof spans_equal_under_embedding_gaussian_theta_transformations_3

theorem bound_with_full_hypotheses {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : bounded_height_framework.finite_type_bound_property B) (hS : bounded_height_framework.bounded_integral_presentation.bounded_ideal_membership_degree G)
    (rational_integral_bound : bounded_height_framework.bounded_integral_presentation.rational_solvability_integral_bound G₂) (h_bound_22 : bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁)
    (hθ : cone_existence_property_gaussian_theta_transformations_2 G' M₀) (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂)
    (hd : genus2_frame_multiplicativity_gaussian_theta_transformations_3) :
    height_bound_with_constants (case_split_bound_gaussian_theta_transformations M₁ M₂ M₀)
      (adjusted_error_constant C₁ (scaled_cone_bound G' expr_g
        (aux_bound_full B G G₁ G₂))) :=
  main_result_assembly_gaussian_theta_transformations h₁ h₂ (bound_with_theta_property hB hS rational_integral_bound h_bound_22 hθ) hd

theorem computability_of_composed_bound_gaussian_theta_transformations {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => scaled_cone_bound G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold scaled_cone_bound
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_comap_aeval : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp h_comap_aeval hg) (mul.comp hg h_comap_aeval)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp h_comap_aeval) hd
  have hc_quotient : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd hc_quotient

theorem computability_of_full_bound (B : ℕ → ℕ) (hB : Computable B) (hC : bounded_height_framework.finite_type_bound_property B)
    {G' M₀ : ℕ → ℕ} (h_computable_14 : Computable G') (h_computable_16 : Computable M₀) (hθ : cone_existence_property_gaussian_theta_transformations_2 G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (h_computable_19 : Computable₂ M₁)
    (c1_computable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computable_m2 : Computable M₂) (h₁ : uniform_height_bound_gte2 M₁ C₁) (h₂ : simplified_cone_property M₂)
    (hd : genus2_frame_multiplicativity_gaussian_theta_transformations_3) : effective_height_bound_exists_gaussian_theta_transformations := by
  obtain ⟨C, geometric_decay_term_power_sum_bounds, hS⟩ := computable_B_implies_computable_bound B hB hC
  obtain ⟨F, cF, hF⟩ := exists_computable_growth_cone_frame_gaussian_theta_transformations_2
  have h₈ := bounded_property_from_cone_gaussian_theta_transformations_2 G' M₀ F C hθ hS hF spans_equal_under_embedding_gaussian_theta_transformations_3
  exact final_computability h_computable_19 c1_computable computable_m2 h_computable_16 (computability_of_composed_bound_gaussian_theta_transformations h_computable_14 cF geometric_decay_term_power_sum_bounds) h₁ h₂ h₈ hd

end bounded_height_framework.gaussian_theta_transformations
