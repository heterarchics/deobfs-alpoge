import Proofs.computable_height_bound_4
import Proofs.combined_bound_function
import Proofs.computable_nat_ops
import Proofs.height_bound_composite
import Proofs.transformed_array_property
import Proofs.composite_bound_property
import Proofs.bounded_height_growth
import Proofs.computability_abc_alias
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound
import Proofs.bound_expression_positivity
import Proofs.oracle_degree_bound_2
import Proofs.computable_base_sequence
import Proofs.mul_height_orthogonality
import Proofs.finite_place_norm_bounds
import Proofs.gram_matrix_duality
import Proofs.degree_bound_estimates
import Proofs.computable_height_compositions
import Proofs.weighted_sum_inequality
import Proofs.infinite_place_reindex
import Proofs.place_bound_determinant
import Proofs.finite_place_conclusion
import Proofs.house_cofactor_bounds
import Proofs.real_inequality_base_case
import Proofs.recursive_sequence_bounds
import Proofs.smooth_lattice_height_bounds
import Proofs.lattice_height_reduction
import Proofs.valuation_monomial_bounds
import Proofs.polynomial_degree_bounds_2
import Proofs.parameter_arithmetic_inequalities
import Proofs.witt_vector_frobenius_6
import Proofs.norm_height_inequality
import Proofs.height_lattice_valuations
import Proofs.uniform_approx_bound
import Proofs.hilbert_matrix_identities
import Proofs.mulheight_pair_reduction
import Proofs.infinite_place_height_bounds
import Proofs.log_factorial_height_bound
import Proofs.matrix_norm_permutation_bound
import Proofs.mixed_embedding_span
import Proofs.archimedean_height_bounds
import Proofs.trdeg_adjoin_schwarz_lemma
import Proofs.finite_place_valuation_height
import Proofs.minkowski_bound_number_field
import Proofs.discriminant_embedding_bound
import Proofs.lattice_height_chain
import Proofs.cauchy_binet_formula
import Proofs.ultrametric_determinant_bound
import Proofs.fin_sum_map_determinant
import Proofs.height_and_successive_min
import Proofs.multiplicative_height_bound
import Proofs.orthogonal_vector_height
import Proofs.place_norm_properties
import Proofs.place_height_evaluation
import Proofs.height_degree_formula
import Proofs.height_product_formula_2
import Proofs.composite_height_bound
import Proofs.place_norm_monotonicity
import Proofs.sum_zero_vector_height
import Proofs.binary_vector_height_bound
import Proofs.height_coordinate_bound
import Proofs.degree_bound_coefficient
import Proofs.finite_place_norm
import Proofs.independent_matrix_nonvanish
import Proofs.composite_bound_computable
import Proofs.computable_bound_evaluation
import Proofs.siegel_height_bound
import Proofs.nonzero_subsum_dot_product
import Proofs.height_bound_existence
import Proofs.witt_vector_approximation_6
import Proofs.weighted_homogeneous_grading
import Proofs.witt_vector_truncation_4
import Proofs.teichmuller_weight_finsupp
import Proofs.bounded_degree_filtration
import Proofs.valuation_frobenius_factorization
import Proofs.witt_vector_approximation_2
import Proofs.subspace_theorem_instance

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open bounded_height_framework.E

def five_arg_bound_composition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := shifted_bound_function_height_and_lattice_definitions (combined_bound_function_height_and_lattice_definitions (composed_bound e_base_sequence combined_degree_bound_bounded_height_framework) composite_bound_definition)

def wrapped_five_arg_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := doubled_bound_function five_arg_bound_composition

def max_bound_with_degree_params (n R d t : ℕ) : ℕ :=
  max (composite_function_stage1 five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two n R d t) (four_pow_n_times_n_n_plus_one n)

theorem main_existence_result : main_existence_statement_height_and_lattice_definitions_2 :=
  main_implication_chain_instance main_existence_statement_proof derivative_support_bound_instance evaluation_vanishing_bound_main main_theorem_statement_instance_height_and_lattice_definitions
  frobenius_membership_instance main_approximation_unconditional submodule_membership_statement_instance

theorem number_field_bound_property_holds : number_field_bound_property_height_and_lattice_definitions composite_bound_definition :=
  main_theorem_2 _ _ _ unconditional_infinite_place_construction
    (term_fqhtlf (theorem_height_and_lattice_definitions_3 uniform_approximation_bound_by_degree_height_and_lattice_definitions norm_height_inequality_instance)
      weighted_sum_inequality_instance)
    (main_result_131 hilbert_matrix_orthogonal_vector_proportionality height_reduction_two_coordinates_exists simultaneous_rational_approximation_theorem) base_case_bound_property_instance inductive_step_bound_property_height_and_lattice_definitions_2 norm_height_inequality_instance

theorem schwarz_lemma_type_ii_for_exp_poly_linear_combo : schwarz_lemma_type_II (exp_poly_linear_combo two_d_times_d_plus_one) :=
  sequence_property_preservation_height_and_lattice_definitions matrix_permutation_norm_bound_height_and_lattice_definitions_2 approximation_degree_bound_2d_d_plus_1

theorem schwarz_lemma_type_i_for_six_times_product_bound : schwarz_lemma_type_I six_times_product_bound := main_result_with matrix_permutation_norm_bound_height_and_lattice_definitions_2

theorem gap_principle_span_for_cubic_exp_bound : gap_principle_span (cubic_exp_bound six_times_product_bound) := trdeg_adjoin_element schwarz_lemma_type_i_for_six_times_product_bound

section

theorem main_existence_statement_via_auxiliary : main_existence_statement_height_and_lattice_definitions_4 :=
  secondary_implication_chain_height_and_lattice_definitions_3 main_existence_result instance_height_and_lattice_definitions parameter_arithmetic_inequality_bounds frobenius_membership_instance

theorem main_approximation_conjecture_for_five_arg_function : main_approximation_conjecture_height_and_lattice_definitions five_arg_bound_composition :=
  combined_bound_with_diagonal finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation composed_uniform_bound_height_and_lattice_definitions_2 k_squared_reduction_height_and_lattice_definitions_3 cardinality_degree_bounds_hold
    discriminant_log_bound_holds number_field_bound_property_holds (main_existence_statement_via_auxiliary) implies_second_property_instance

theorem main_height_bound_for_wrapped_five_arg_function : main_height_bound_statement_height_and_lattice_definitions wrapped_five_arg_bound := implies_third_property_instance _ (main_approximation_conjecture_for_five_arg_function)

theorem orthogonal_constant_function_via_composite_bound : orthogonal_constant_function (composite_function_stage1 wrapped_five_arg_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) :=
  stage1_satisfies_property (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_b generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound successive_minimum_bound_theorem orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance
    integral_scaling_bound_height_and_lattice_definitions_3

theorem orthogonal_existence_with_constant_height_and_lattice_definitions_3 : orthogonal_existence_with_constant_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, orthogonal_constant_function_via_composite_bound n R d t hn⟩

theorem integer_orthogonal_constant_function_applied : integer_orthogonal_constant_function (composite_function_stage2 wrapped_five_arg_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two factorial_quadratic_bound) :=
  stage2_satisfies_property (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_b generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound successive_minimum_bound_theorem orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance
    integral_scaling_bound_height_and_lattice_definitions_3 main_theorem_hypotheses_instance_height_and_lattice_definitions galois_discriminant_factorial_bound_composition
    height_preserved_under_embedding_height_and_lattice_definitions_2 height_preserved_under_automorphism_main integer_relation_height_bound_theorem

theorem integer_orthogonal_existence_with_constant_height_and_lattice_definitions_3 : integer_orthogonal_existence_with_constant_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, integer_orthogonal_constant_function_applied n R d t hn⟩

theorem simplified_orthogonal_constant_pair_applied : simplified_orthogonal_constant_pair (composite_function_stage1 wrapped_five_arg_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) four_pow_n_times_n_plus_one_sq :=
  main_bound_with_composite_function (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_a_3 generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound submodule_dimension_bound_result orthogonal_vector_height_bound_height_and_lattice_definitions
    denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3 main_result_height_axioms_conjunction

theorem simplified_orthogonal_existence_height_and_lattice_definitions_3 : simplified_orthogonal_existence_height_and_lattice_definitions_2 :=
  ⟨four_pow_n_times_n_plus_one_sq, fun n R d t hn => ⟨_, simplified_orthogonal_constant_pair_applied n R d t hn⟩⟩

theorem uniform_separate_height_bound_applied : uniform_separate_height_bound (composite_function_stage1 five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) four_pow_n_times_n_n_plus_one :=
  main_bound_under_hypotheses_height_and_lattice_definitions (main_approximation_conjecture_for_five_arg_function) height_bound_function_existence refined_height_bound_explicit_instance generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound submodule_dimension_bound_result
    orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3

theorem exists_separate_height_bound_height_and_lattice_definitions_3 : exists_separate_height_bound_height_and_lattice_definitions_2 :=
  ⟨four_pow_n_times_n_n_plus_one, fun n R d t hn => ⟨_, uniform_separate_height_bound_applied n R d t hn⟩⟩

theorem uniform_height_bound_applied : uniform_height_bound_height_and_lattice_definitions_2 (max_bound_with_degree_params) :=
  max_bound_combined (main_approximation_conjecture_for_five_arg_function) height_bound_function_existence refined_height_bound_explicit_instance generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound submodule_dimension_bound_result
    orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3 main_result_height_axioms_conjunction

theorem exists_height_bound_height_and_lattice_definitions_4 : exists_height_bound_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, uniform_height_bound_applied n R d t hn⟩

theorem uniform_height_bound_applied_to_helper_composition : uniform_height_bound_height_and_lattice_definitions_3 (helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two) :=
  helper_satisfies_property (main_approximation_conjecture_for_five_arg_function) height_bound_function_existence main_propositional_implication_instance generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound integral_scaling_bound_height_and_lattice_definitions_3
    sum_zero_shift_not_in_submodule_height_and_lattice_definitions_2

theorem height_bound_existence_height_and_lattice_definitions : height_bound_exists_height_and_lattice_definitions := fun n d t hn => ⟨_, uniform_height_bound_applied_to_helper_composition n d t hn⟩

theorem computable_bound_family_applied_to_shifted_bound : computable_bound_family (bound_A_shifted (helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two)) :=
  transformed_array_property (uniform_height_bound_applied_to_helper_composition) sum_zero_vector_height_bound_height_and_lattice_definitions_2 height_drop_coordinate_bound_main discriminant_log_identity_main_result
    main_theorem_instance

theorem discriminant_height_bound_existence_height_and_lattice_definitions : discriminant_height_bound_exists := fun n d t hn => ⟨_, computable_bound_family_applied_to_shifted_bound n d t hn⟩

theorem uniform_dual_height_bound_applied_to_combined_and_degree : uniform_dual_height_bound (combined_bound_height_and_lattice_definitions (max_bound_with_degree_params) degree_bound_coeff) :=
  composite_satisfies_property_simple (uniform_height_bound_applied) degree_bound_satisfies_main_inequality nonneg_discriminant_property_theorem nonvanishing_rows_of_independent_column_matrix main_theorem_instance

theorem dual_height_bound_existence_height_and_lattice_definitions : dual_height_bound_exists := fun n q d t hn => ⟨_, uniform_dual_height_bound_applied_to_combined_and_degree n q d t hn⟩

end

theorem combined_degree_bound_is_computable_height_and_lattice_definitions : Computable combined_degree_bound_bounded_height_framework := weak_weight_structure.computability_of_combined_degree_bound_holds weak_weight_structure.primrec2_pow_primitive_recursive_computability_2 weak_weight_structure.primcodable_arithmetic_closure_proof

theorem triple_composition_of_bounds_is_computable : Computable (composed_bound e_base_sequence combined_degree_bound_bounded_height_framework) :=
  show Computable fun k => (e_base_sequence (combined_degree_bound_bounded_height_framework k) + 1) * (combined_degree_bound_bounded_height_framework k + 1) from
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (bounded_height_framework.diophantine_approximation_bounds_2.computable_instance_for_E.comp combined_degree_bound_is_computable_height_and_lattice_definitions) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework combined_degree_bound_is_computable_height_and_lattice_definitions (computable_const_bound_expression_positivity 1))

theorem computable_choose_two_on_triple : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (computable_mul_bounded_height_framework Computable.fst (computable_nat_sub_height_and_lattice_definitions Computable.fst (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computability_six_times_product_bound : Computable fun p : ℕ × ℕ × ℕ => six_times_product_bound p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 6) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))
      (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2)))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp Computable.snd))
        (computable_const_bound_expression_positivity 2)))

theorem computability_exp_poly_linear_combo :
    Computable fun p : ℕ × ℕ × ℕ => exp_poly_linear_combo two_d_times_d_plus_one p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.fst) Computable.fst) (computable_pow_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 2)))
      (computable_mul_bounded_height_framework Computable.fst (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (Computable.snd.comp Computable.snd))
        (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_bound_expression_positivity 1))))

theorem computability_cubic_exp_bound : Computable fun p : ℕ × ℕ × ℕ => cubic_exp_bound six_times_product_bound p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * six_times_product_bound p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework Computable.fst computability_six_times_product_bound)
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 16) (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (Computable.fst.comp Computable.snd) Computable.fst) (computable_const_bound_expression_positivity 1)))
        (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.fst)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 3)))

theorem computability_degree_bound_coefficient : Computable fun p : ℕ × ℕ => degree_bound_coeff p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_factorial_height_and_lattice_definitions_2 (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)))) (computable_pow_bounded_height_framework Computable.snd (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 2)))

theorem computability_two_d_plus_two : Computable two_d_plus_two :=
  show Computable fun d : ℕ => 2 * d + 2 from computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.id) (computable_const_bound_expression_positivity 2)

theorem computability_factorial_quadratic_bound : Computable factorial_quadratic_bound :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_pow_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 Computable.id) (computable_const_bound_expression_positivity 2)))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_factorial_height_and_lattice_definitions_2 Computable.id)) (computable_pow_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 2)))
        (computable_add_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 2)))

theorem computable_third_projection_on_triple : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computability_five_arg_nat_function :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => five_arg_bound_composition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computability_preservation_prop_instance _ composite_bound_definition triple_composition_of_bounds_is_computable five_arg_function_computability_instance

theorem computability_wrapped_five_arg_function :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => wrapped_five_arg_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_add_bounded_height_framework (computable_compose5 (C := five_arg_bound_composition) computability_five_arg_nat_function Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
        (computable_const_bound_expression_positivity 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_const_bound_expression_positivity 1)))

theorem computable_seven_arg_composition_on_triple :
    Computable fun p : ℕ × ℕ × ℕ => helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two p.1 p.2.1 p.2.2 :=
  computable_composite_seven_argument (Cₛ := fun _ _ _ => 0) computability_five_arg_nat_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound (Computable.const 0) computability_two_d_plus_two Computable.fst
    (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem computable_max_bound_function_on_quadruple :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => max_bound_with_degree_params p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_composite_seven_argument computability_five_arg_nat_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound computable_third_projection_on_triple computability_two_d_plus_two Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (four_pow_n_times_n_n_plus_one_computable.comp Computable.fst)


theorem implies_computable_orthogonal_constant : computable_orthogonal_constant :=
  computable_composite_full_with_structural_hypotheses computability_wrapped_five_arg_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound computable_third_projection_on_triple computability_two_d_plus_two (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_b
    generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound successive_minimum_bound_theorem orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3

theorem implies_computable_function_exists : computable_function_exists :=
  computable_composite_full_extended_with_structural_hypotheses computability_wrapped_five_arg_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound computable_third_projection_on_triple computability_two_d_plus_two computability_factorial_quadratic_bound (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_b
    generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound successive_minimum_bound_theorem orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3
    main_theorem_hypotheses_instance_height_and_lattice_definitions galois_discriminant_factorial_bound_composition height_preserved_under_embedding_height_and_lattice_definitions_2 height_preserved_under_automorphism_main
    integer_relation_height_bound_theorem

theorem implies_computable_simplified_orthogonal_constants : computable_simplified_orthogonal_constants :=
  computable_main_bound computability_wrapped_five_arg_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound computable_third_projection_on_triple computability_two_d_plus_two (main_height_bound_for_wrapped_five_arg_function) subspace_theorem_main_instance main_theorem_a_3
    generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound submodule_dimension_bound_result orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance integral_scaling_bound_height_and_lattice_definitions_3
    main_result_height_axioms_conjunction

theorem implies_computable_height_bound_exists : computable_height_bound_exists_height_and_lattice_definitions_2 :=
  computable_height_bound_exists_height_and_lattice_definitions_4 computability_five_arg_nat_function computability_six_times_product_bound computability_exp_poly_linear_combo computability_cubic_exp_bound computable_third_projection_on_triple computability_two_d_plus_two (main_approximation_conjecture_for_five_arg_function) height_bound_function_existence
    refined_height_bound_explicit_instance generalized_approximation_property_holds schwarz_lemma_type_i_for_six_times_product_bound schwarz_lemma_type_ii_for_exp_poly_linear_combo determinant_map_is_multiplicative determinant_bound_with_weights_height_and_lattice_definitions_3 ultrametric_determinant_bound_height_and_lattice_definitions_3 exterior_power_orthogonality_result gap_principle_span_for_cubic_exp_bound submodule_dimension_bound_result orthogonal_vector_height_bound_height_and_lattice_definitions denominator_clearing_identity_instance
    integral_scaling_bound_height_and_lattice_definitions_3

theorem implies_computable_height_bound : computable_height_bound_height_and_lattice_definitions_2 :=
  ⟨fun p => max_bound_with_degree_params p.1 p.2.1 p.2.2.1 p.2.2.2, computable_max_bound_function_on_quadruple, uniform_height_bound_applied⟩

theorem implies_computable_uniform_height_bound_exists : computable_uniform_height_bound_exists :=
  ⟨fun p => helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two p.1 p.2.1 p.2.2, computable_seven_arg_composition_on_triple, uniform_height_bound_applied_to_helper_composition⟩

theorem computable_bound_existence_height_and_lattice_definitions : exists_computable_bound_height_and_lattice_definitions :=
  ⟨fun p => bound_A_shifted (helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two) p.1 p.2.1 p.2.2,
    computable_add_bounded_height_framework (computable_triple_apply_height_and_lattice_definitions (C := helper_composition_with_zero_function five_arg_bound_composition six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two) (computable_seven_arg_composition_on_triple) Computable.fst
        (Computable.fst.comp Computable.snd)
        (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework computable_choose_two_on_triple (computable_const_bound_expression_positivity 1))))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.fst) Computable.fst),
    computable_bound_family_applied_to_shifted_bound⟩

set_option maxHeartbeats 2000000 in
theorem computable_c_implies_uniform_dual_bound {C_c : ℕ → ℕ → ℕ} (hP : main_inequality_property_height_and_lattice_definitions C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    computable_uniform_dual_bound_exists := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => max_bound_with_degree_params p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_compose4 (C := max_bound_with_degree_params) computable_max_bound_function_on_quadruple Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_bound_expression_positivity 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework (Computable.snd.comp (Computable.snd.comp Computable.snd)) (computable_const_bound_expression_positivity 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_const_bound_expression_positivity 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (max_bound_with_degree_params p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => combined_bound_height_and_lattice_definitions max_bound_with_degree_params C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold combined_bound_height_and_lattice_definitions; rfl
  exact ⟨_, hM', composite_satisfies_property_simple uniform_height_bound_applied hP nonneg_discriminant_property_theorem nonvanishing_rows_of_independent_column_matrix main_theorem_instance⟩

theorem unconditional_uniform_dual_bound_existence : computable_uniform_dual_bound_exists := computable_c_implies_uniform_dual_bound degree_bound_satisfies_main_inequality computability_degree_bound_coefficient

end

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
