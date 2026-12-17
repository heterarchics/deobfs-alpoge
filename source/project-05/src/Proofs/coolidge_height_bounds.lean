module
public import Proofs.height_bounds_monotonicity
public import Proofs.poly_squarefree_conjecture
public import Proofs.algebraic_height_bounds_6
public import Proofs.polynomial_eval_height
public import Proofs.rational_height_log
public import Proofs.height_bound_algebraic_root
public import Proofs.height_spectrum_bound
public import Proofs.linear_system_height_bound
public import Proofs.coefficient_height_bounds
public import Proofs.polynomial_height_bounds_4
public import Proofs.sylvester_matrix_height
public import Proofs.bezout_degree_bound_2
public import Proofs.iterate_growth_height
public import Proofs.height_bound_minpoly
public import Proofs.separable_minpoly_lift
public import Proofs.bounded_poly_height_count
public import Proofs.sparse_poly_bound
public import Proofs.denominator_clearing_bogomolny
public import Proofs.lift_bogomolny_bound
public import Proofs.bogomolny_set_bound
public import Proofs.computable_sum_transform
public import Proofs.computable_height_functions
public import Proofs.falling_factorial_coeff_bound
public import Proofs.lift_height_bounds
public import Proofs.algebraic_height_bounds_7
public import Proofs.taylor_shift_mahler_measure
public import Proofs.quadratic_recurrence_power
public import Proofs.monic_divisibility_power
public import Proofs.separable_polynomial_lift
public import Proofs.monotone_shifted_product
public import Proofs.homogeneous_height_bound
public import Proofs.bezout_homogeneous_lift
public import Proofs.lift_height_bound_2
public import Proofs.height_iteration_bounds
public import Proofs.height_one_spectrum_bound
public import Proofs.surjective_periodic_dynamics
public import Proofs.slope_parametrize_poly
public import Proofs.simple_root_nonvanishing
public import Proofs.resultant_wronskian_jacobian
public import Proofs.coprime_factorization_fiber
public import Proofs.resultant_nonvanishing
public import Proofs.iterate_height_bounds
public import Proofs.valuation_iterate_bounds
public import Proofs.valuation_lift_bound
public import Proofs.algebraic_height_bounds_3
public import Proofs.height_valuation_growth_bounds
public import Proofs.algebraic_height_bounds
public import Proofs.poly_orbit_homogenization
public import Proofs.sextic_radical_growth_bounds
public import Proofs.denominator_height_bounds
public import Proofs.iterate_closure_properties
public import Proofs.complex_affine_normalization
public import Proofs.complex_inversion_geometry
public import Proofs.log_height_sum_bound_3
public import Proofs.valuation_sum_log_norm
public import Proofs.resultant_height_lift_chain
public import Proofs.lift_growth_interpolation
public import Proofs.coeff_poly_evaluation_matrix
public import Proofs.coprime_bezout_height
public import Proofs.polynomial_root_height_bound
public import Proofs.quadratic_field_transfer
public import Proofs.rational_distance_main
public import Proofs.quadratic_zero_set_geometry
public import Proofs.ring_hom_lift_bounds
public import Proofs.affine_map_preimage_growth
public import Proofs.lift_preserves_properties_2
public import Proofs.isometry_crossing_preservation
public import Proofs.euclidean_complex_isometry
public import Proofs.ratio_set_circle_bounds
public import Proofs.vanishing_polynomial_finite
public import Proofs.ball_avoiding_curves
public import Proofs.valuation_height_sum_bounds
public import Proofs.galois_height_lifting
public import Proofs.quadratic_field_heights
public import Proofs.gaussian_integer_height
public import Proofs.rational_distance_property
public import Proofs.polynomial_coefficient_bounds
public import Proofs.rational_distance_sets_2
public import Proofs.rational_distance_sets
public import Proofs.bivariate_poly_vanishing
public import Proofs.nodal_weight_height_bounds
public import Proofs.height_valuation_finiteness
public import Proofs.rational_distance_points

public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField bounded_height_framework.V.algebraic_independence_bounding

private theorem private_at_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : eventually_shifted G 2 level2_property_bundle :=
  level2_property_bundle_holds height_bound_algebraic_root_algebraic_height_bounds_2_2 main_result_84 opaque_theorem_10
    main_3 main_result_71 lift_implies_height_bounded_factor_alias
    lift_implies_height_bounded_minpoly_instance lift_implies_height_bounded_separable_lift_proof lift_implies_bounded_height_count_corollary main_result_111 hG

section finset_is_range_of_embedding

variable {C : ℕ → ℕ → ℕ → ℕ → ℕ}

private theorem private_properties_of_transformed_C (hC : additive_height_bound C) :
    (no_perfect_power_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧ second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (defined_natural_function_composition C 2)) ∧
      perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧
        no_rational_square_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧ no_square_values_on_arithmetic_progression (defined_natural_function_composition C 3) :=
  base_case_properties_of_transformed_C lift_condition_chain_result lift_implies_height_bound_condition lift_height_implies_mahler_measure_bound lift_mahler_implies_nonvanishing
    consequence_pair_one main_result_consequence_pair_two consequence_pair_3_holds hC

theorem shifted_coolich_bound_at_2 (hC : additive_height_bound C) : second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (defined_natural_function_composition C 2) := (private_properties_of_transformed_C hC).1.2

theorem coolich_function_satisfies_algebraic_height_bounds_2_2 (hC : additive_height_bound C) : no_perfect_power_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) := (private_properties_of_transformed_C hC).1.1

theorem coolich_function_satisfies_algebraic_height_bounds_2_3 (hC : additive_height_bound C) : perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 (defined_natural_function_composition C) :=
  (private_properties_of_transformed_C hC).2.1

theorem coolich_function_satisfies_algebraic_height_bounds_2_4 (hC : additive_height_bound C) : no_rational_square_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) := (private_properties_of_transformed_C hC).2.2.1

theorem shifted_product_satisfies (hC : additive_height_bound C) :
    no_nonsquare_rational_square_values_mod_M fun r => (r + 1) * (defined_natural_function_composition C r + 1) :=
  monotone_shifted_product_property ((four_arg_sum_is C).1.iterate _) (coolich_function_satisfies_algebraic_height_bounds_2_4 hC)

theorem shifted_coolich_bound_at_3 (hC : additive_height_bound C) : no_square_values_on_arithmetic_progression (defined_natural_function_composition C 3) :=
  (private_properties_of_transformed_C hC).2.2.2

end finset_is_range_of_embedding

private theorem finrank_bound_implies_orbit_prime_divisor_properties {A : ℕ → ℕ → ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : Module.finrank ℚ F ≤ g) (hL : number_field_height_property F (iterate_power (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) 2) g) :
    orbit_prime_divisor_existence F g (derived_bound_function_at_nine A g) ∧ orbit_prime_divisor_with_coprime F g (derived_bound_function_at_nine A g) :=
  have hT := private_at_two (four_arg_sum_is A).iterated_99_composition.iterated_99_composition
  level2_and_level5_imply_conclusion height_bound_polynomial_evaluation_algebraic_height_bounds_2_3 height_bound_algebraic_root_algebraic_height_bounds_2_2 main_result_lift_preserves_univariate_bound
    finite_exceptional_set_bound_holds (surjective_dynamics_implies_polynomial_factor_bound surj_dynamics_finite_fixed_points_main)
    (closure_nonvanishing_implies_large_fiber algebraic_closure_nonvanishing_main) coprime_factorization_from_fiber_holds
    lift_preserves_height_inequality_algebraic_height_bounds_2_2 lift_implies_height_inequality lift_implies_height_inequality_for_separable_polynomials hT
    (level5_property_bundle_holds finite_exceptional_set_for_heights_algebraic_height_bounds_2_2 main_theorem_44 main_result_111
      homogeneous_height_bound_proof lift_preserves_decomposition_main main_theorem_12 lift_preserves_sum_bound_algebraic_height_bounds_2_3
      resultant_nonvanishing_alias lift_preserves_height_bound_algebraic_height_bounds_2_2 lift_preserves_valuation_bound_algebraic_height_bounds_2_3 lift_preserves_minimal_valuation_algebraic_height_bounds_2_2
      (four_arg_sum_is A) hT) hF hL

theorem implies_via_algebraic_height_bounds_2_2 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : diophantine_approximation_simple F C) : uniform_bound_orbit_prime F (derived_bound_function_at_nine fun e H _ n => C e H n) :=
  fun g hF => (finrank_bound_implies_orbit_prime_divisor_properties hF (height_bound_from_number_field_bound h (transform_bound_inequality _ 2) g)).1

theorem implies_via_algebraic_height_bounds_2_3 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : diophantine_approximation_simple F C) : uniform_bound_orbit_prime_coprime F (derived_bound_function_at_nine fun e H _ n => C e H n) :=
  fun g hF => (finrank_bound_implies_orbit_prime_divisor_properties hF (height_bound_from_number_field_bound h (transform_bound_inequality _ 2) g)).2

theorem implies_via_algebraic_height_bounds_2_4 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) :
    global_uniform_bound_algebraic_height_bounds_2 (derived_bound_function_at_nine A) :=
  fun _ _ _ _ hF => finrank_bound_implies_orbit_prime_divisor_properties hF.1 (height_bound_from_five_var_bound h (transform_bound_inequality A 2) hF)

theorem over_Q_implies_via {C : ℕ → ℕ → ℕ → ℕ} (h : diophantine_approximation_simple ℚ C) :
    integer_orbit_new_prime_divisor (derived_bound_function_at_nine fun e H _ n => C e H n) :=
  main_orbit_prime_divisor_result _ height_rational_characterization_algebraic_height_bounds_2_3 (implies_via_algebraic_height_bounds_2_2 h)

theorem implies_with_discriminant_factor_algebraic_height_bounds_2_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) (F : Type)
    [Field F] [NumberField F] :
    uniform_bound_orbit_prime F
      (derived_bound_function_at_nine fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  implies_via_algebraic_height_bounds_2_2 (height_one_spectrum_bound_for_number_field h F)

theorem implies_with_discriminant_factor_algebraic_height_bounds_2_3 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A)
    (F : Type) [Field F] [NumberField F] :
    uniform_bound_orbit_prime_coprime F
      (derived_bound_function_at_nine fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  implies_via_algebraic_height_bounds_2_3 (height_one_spectrum_bound_for_number_field h F)

theorem implies_via_at_1 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) :
    integer_orbit_new_prime_divisor (derived_bound_function_at_nine fun e H _ n => A e H 1 n) :=
  over_Q_implies_via (abc_triple_implies_rational_sequence h)

private theorem and_implies_algebraic_height_bounds_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hR : height_bound_property_algebraic_height_bounds_2 (iterate_power G 0)) :
    eventually_shifted G 4 fun G' => plane_curve_lift G' ∧ sphere_lift G' :=
  level4_property_bundle_holds height_rational_characterization_algebraic_height_bounds_2_3 height_bound_algebraic_root_algebraic_height_bounds_2_2 alias_of_main_theorem
    nonreal_to_real_lift_chain_proof distance_lift_prop_holds nonreal_to_curve_lift_chain_instance
    sphere_lift_chain_main_theorem hG hR

private theorem and_implies_at_8 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (hA : ∀ b, four_arg_sum_bound A b ≤ G b) : eventually_shifted G 8 growth_function_implies_partition_property :=
  level8_property_bundle_holds height_bound_polynomial_evaluation_algebraic_height_bounds_2_3 height_rational_characterization_algebraic_height_bounds_2_3 height_bound_algebraic_root_algebraic_height_bounds_2_2
    finite_exceptional_set_for_heights_algebraic_height_bounds_2_2 main_result_84 opaque_theorem_10 main_theorem_44
    main_result_lift_preserves_univariate_bound univariate_implies_set_bound_main log_height_sum_bound_main galois_height_lift_chain_main
    resultant_height_lift_chain_main lift_implies_interpolation_bound_algebraic_height_bounds_2_2 lift_implies_vanishing_polynomials_main
    lift_implies_coprime_evaluation_bound_algebraic_height_bounds_2_3 lift_implies_bilinear_height_bound_algebraic_height_bounds_2_3 lift_implies_complex_transfer_holds
    hypothesis_implies_rational_distance_main bilinear_form_zero_set_is_finite_algebraic_height_bounds_2_2 lift_implies_complex_interpolation_bound_alias
    lift_preserves_growth_implies_property_a hG (private_at_two hG) fun _ _ _ _ hF =>
      height_bound_from_five_var_bound h (fun b => (hA b).trans (element_le_sum_abs hG 2 b)) hF

theorem kernel_implies_two_properties {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) :
    bounded_function_crossing_bound (iterated_bound_from_four_arg_function fun e H _ n => K e H n) ∧
      sphere_covering_property (iterated_bound_from_four_arg_function fun e H _ n => K e H n) := by
  have hG := four_arg_sum_is fun e H _ n => K e H n
  have h₁ := and_implies_algebraic_height_bounds_2 hG (height_bound_from_three_var_bound h fun g e he =>
    (term_le_bound (fun e H _ n => K e H n) he le_rfl le_rfl le_rfl).trans (element_le_sum_abs hG 0 g))
    12 (by norm_num)
  exact ⟨(conditions_imply_pair _).1 h₁.1, (conditions_imply_pair _).2 h₁.2⟩

theorem four_arg_implies_property {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) :
    grid_line_covering_with_exception (iterated_bound_from_four_arg_function A) :=
  (growth_conditions_imply_pair _).1
    (and_implies_at_8 h (four_arg_sum_is A) (fun _ => le_rfl) 12 (by norm_num))

theorem three_pow_construction_two_properties {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A) :
    bounded_function_crossing_bound (iterated_bound_from_four_arg_function fun e H _ n => 3 ^ A e H 1 n) ∧
      sphere_covering_property (iterated_bound_from_four_arg_function fun e H _ n => 3 ^ A e H 1 n) :=
  kernel_implies_two_properties (abc_triple_implies_power_of_three h)

theorem sum_of_A_and_K_four_properties {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : multiplicative_height_bound_valuation_height_bounds_5 A)
    (hK : resultant_height_bound_general K) :
    grid_covering_finite_exception (iterated_bound_from_four_arg_function fun e H d n => A e H d n + K e H n) ∧
      grid_covering_or_cardinality_bound (iterated_bound_from_four_arg_function fun e H d n => A e H d n + K e H n) ∧
      vanishing_polynomial_degree_bound (iterated_bound_from_four_arg_function fun e H d n => A e H d n + K e H n) ∧
      dense_complement_property (iterated_bound_from_four_arg_function fun e H d n => A e H d n + K e H n) := by
  have hG := four_arg_sum_is fun e H d n => A e H d n + K e H n
  refine level12_transform_properties distance_lift_prop_holds lift_preserves_property_b_algebraic_height_bounds_2_3
    growth_conditions_imply_pair main_result_13 is_algebraic_height_bounds_2
    lift_preserves_dense_complement_restatement hG (and_implies_algebraic_height_bounds_2 hG (height_bound_from_three_var_bound hK fun g e he => ?_))
    (and_implies_at_8 hA hG fun b => ?_)
  · exact ((Nat.le_add_left _ _).trans (term_le_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (element_le_sum_abs hG 0 g)
  · unfold four_arg_sum_bound
    gcongr
    exact Nat.le_add_right _ _

theorem sum_of_A_and_K_single_property {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : multiplicative_height_bound_valuation_height_bounds_5 A)
    (hK : resultant_height_bound_general K) :
    grid_covering_with_restricted_property (iterated_bound_from_four_arg_function fun e H d n => A e H d n + K e H n) := by
  have hG := four_arg_sum_is fun e H d n => A e H d n + K e H n
  have hF := and_implies_algebraic_height_bounds_2 hG (height_bound_from_three_var_bound hK fun g e he =>
    ((Nat.le_add_left _ _).trans (term_le_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (element_le_sum_abs hG 0 g))
  have hC := and_implies_at_8 hA hG fun b => by
    unfold four_arg_sum_bound
    gcongr
    exact Nat.le_add_right _ _
  have h₈ := hF 8 (by norm_num)
  exact (eventually_shifted.borel_step hG 8 fun _ l => property_c_implies_property_d_2 _
    (lift_preserves_property_c_algebraic_height_bounds_2_3 _ _ l
      (distance_lift_prop_holds _ _ (lift_monotone_in_index hG (by norm_num : 7 < 8))) h₈.1 h₈.2
      (hC 8 le_rfl))) 12 (by norm_num)

theorem sum_A_plus_three_pow_four_properties {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : multiplicative_height_bound_valuation_height_bounds_5 A) :
    grid_covering_finite_exception (iterated_bound_from_four_arg_function fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      grid_covering_or_cardinality_bound (iterated_bound_from_four_arg_function fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      vanishing_polynomial_degree_bound (iterated_bound_from_four_arg_function fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      dense_complement_property (iterated_bound_from_four_arg_function fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  sum_of_A_and_K_four_properties hA (abc_triple_implies_power_of_three hA)

theorem sum_A_plus_three_pow_single_property {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : multiplicative_height_bound_valuation_height_bounds_5 A) :
    grid_covering_with_restricted_property (iterated_bound_from_four_arg_function fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  sum_of_A_and_K_single_property hA (abc_triple_implies_power_of_three hA)

theorem sum_B_C_three_properties {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_with_subsets B C) :
    rational_distance_bounded_algebraic_dependence (iterated_bound_from_four_arg_function fun e _ d _ => B e + C e d) ∧
      real_distance_rational_property_four_points (iterated_bound_from_four_arg_function fun e _ d _ => B e + C e d) ∧
      unit_square_rational_distance_property (iterated_bound_from_four_arg_function (fun e _ d _ => B e + C e d) 1) :=
  have h₁ := sum_function_satisfies_property height_rational_characterization_algebraic_height_bounds_2_3 finite_exceptional_set_for_heights_algebraic_height_bounds_2_2
    lift_implies_height_bounded_minpoly_instance main_result_111 lift_preserves_multivariate_bogomolny_property log_height_sum_bound_main
    main_result_algebraic_height_bounds_2 main_result_87 lift_preserves_height_bound_main
    main_result_galois_height lift_preserves_quadratic_descent_algebraic_height_bounds_2_3 lift_preserves_main_property_instance h
  ⟨h₁, main_property_implies_conclusions_2 _ h₁⟩

theorem computable_four_arg_implies_computable_lifts {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable (defined_natural_function_composition A) ∧ Computable (derived_bound_function_at_nine A) ∧ Computable (iterated_bound_from_four_arg_function A) :=
  have hE := computability_of_transform_main A hA
  have hI := computability_of_height_derived_functions
  ⟨(hI _ hE).1 5, (hI _ (hI _ (hI _ hE).2).2).1 9, (hI _ hE).1 12⟩

end valuation_height_bounds_4.algebraic_height_bounds
