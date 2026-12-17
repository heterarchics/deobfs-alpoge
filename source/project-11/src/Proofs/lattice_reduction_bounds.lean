import Proofs.computable_bound_shift
import Proofs.polynomial_system_degree
import Proofs.degree_bound_computability_2
import Proofs.primrec_computability
import Proofs.height_lattice_sum_identities
import Proofs.finite_place_norm_bounds_2
import Proofs.gram_matrix_dual_basis
import Proofs.polynomial_degree_cardinality
import Proofs.weighted_sum_inequality
import Proofs.degree_bound_estimates
import Proofs.polynomial_system_degree_2
import Proofs.volume_estimate_bounds
import Proofs.recursive_sequence_bounds
import Proofs.monotone_height_lattice_bound
import Proofs.smoothness_nullstellensatz
import Proofs.graded_weight_bounds
import Proofs.poly_degree_bounds
import Proofs.arithmetic_parameter_bounds
import Proofs.infinite_place_height
import Proofs.uniform_approximation_bound
import Proofs.hilbert_matrix_orthogonality
import Proofs.mulheight_pair_bound
import Proofs.house_place_bounds
import Proofs.log_factorial_growth_bounds
import Proofs.matrix_vector_decay_bound
import Proofs.approximation_discriminant_bound
import Proofs.derived_function_bound
import Proofs.finite_place_height
import Proofs.discriminant_bound_monomials
import Proofs.fin_sum_det_injectivity
import Proofs.multiplicative_height_bounds
import Proofs.orthogonal_vector_height
import Proofs.place_evaluation_height
import Proofs.height_degree_field_extension
import Proofs.height_product_formula
import Proofs.orthogonality_assembly
import Proofs.sum_zero_vector_height
import Proofs.binary_height_discriminant
import Proofs.place_weight_height_positivity
import Proofs.witt_vector_degree_bound_2
import Proofs.finite_place_norm_bounds
import Proofs.nonvanishing_independent_columns
import Proofs.degree_bound_computability
import Proofs.bounded_integral_vectors
import Proofs.diophantine_approximation
import Proofs.witt_vector_ideal
import Proofs.witt_vector_grading
import Proofs.witt_teichmuller_monomial
import Proofs.bounded_degree_polynomial_existence
import Proofs.filtration_ideal_frobenius_2
import Proofs.polynomial_approximation_bounds
import Proofs.polynomial_system_degree_bounds
import Proofs.primrec_computability
import Proofs.tower_bound_growth

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open bounded_height_framework.E

def auxiliary_five_arg_nat_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := shifted_bound_function_height_and_lattice_definitions
    (combined_bound_function_height_and_lattice_definitions (composed_bound tower_bound_multivariate_polynomial_homogeneous number_field_height_witt.combined_degree_bound_number_field_height_witt)
    five_argument_degree_bound)

def derived_five_arg_nat_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := doubled_bound_function auxiliary_five_arg_nat_bound

def composite_degree_bound_polynomial_system_degree_bounds (n R d t : ℕ) : ℕ :=
  max (composite_function_stage1 auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d =>
      d) two_d_plus_two n R d t) (four_pow_n_times_n_n_plus_one n)

theorem homogeneous_product_decomposition_assertion : homogeneous_product_decomposition :=
  main_theorem_implication_chain main_result_31 derivative_height_bound_polynomial_system_degree_bounds_3 differential_operator_height_bound_polynomial_system_degree_bounds_2
      proves_main_lemma_statement
  frobenius_membership_instance main_approximation_property_unconditional approximation_span_property_polynomial_system_degree_bounds_2

theorem stein_condition_main_theorem : main_theorem_statement_polynomial_system_degree_bounds five_argument_degree_bound :=
  diophantine_approximation_main_result_polynomial_system_degree_bounds _ _ _ unconditional_infinite_place_construction
    (from_polynomial_system_degree_bounds (partial_fraction_decomposition_main_polynomial_system_degree_bounds uniform_approximation_bound_by_degree_height_and_lattice_definitions norm_height_bound_proof)
      weighted_sum_inequality_instance)
    (finite_place_existence_under_height_orthogonality hilbert_matrix_orthogonal_vector_proportionality height_reduction_two_coordinates_exists main_result_instance_polynomial_system_degree_bounds_3) base_case_bound_property_instance
        second_stage_bound_main_result norm_height_bound_proof

theorem lattice_reduction_bound_via_exp_poly_combo : lattice_reduction_bound_property (exp_poly_linear_combo two_d_times_d_plus_one) :=
  integral_element_approximation_from_matrix_bound main_result_21 integral_element_approximation_2

theorem log_product_bound_via_six_times_product : log_product_bound_property six_times_product_bound := matrix_decay_implies_log_product_bound main_result_21

theorem span_equality_bound_via_cubic_exp : span_equality_bound (cubic_exp_bound six_times_product_bound) := derived_function_has_property log_product_bound_via_six_times_product

section

theorem main_existence_statement_polynomial_system_degree_bounds_2 : main_existence_statement_polynomial_system_degree_bounds_3 :=
  secondary_implication_chain_conclusion_polynomial_system_degree_bounds homogeneous_product_decomposition_assertion main_result_instance_polynomial_system_degree_bounds_2 witt_vector_identity_proof frobenius_membership_instance

theorem main_approximation_via_auxiliary_nat_function : main_approximation_conjecture_height_and_lattice_definitions auxiliary_five_arg_nat_bound :=
  iterated_bound_property_polynomial_system_degree_bounds tower_bound_satisfies_finite_type_property_multivariate_polynomial_homogeneous number_field_height_witt.shift_map_composition_number_field_height_witt
      composed_uniform_bound_height_and_lattice_definitions_2 main_result_proof_3
      degree_cardinality_bounds_holds
    discriminant_log_bound_holds stein_condition_main_theorem (main_existence_statement_polynomial_system_degree_bounds_2)
        implies_second_property_polynomial_system_degree_bounds

theorem main_height_bound_via_derived_nat_function : main_height_bound_statement_height_and_lattice_definitions derived_five_arg_nat_bound := implies_third_property_instance _ (main_approximation_via_auxiliary_nat_function)

theorem orthogonal_constant_via_composite_bound : orthogonal_constant_function (composite_function_stage1 derived_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo
    two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) :=
  diophantine_representation_main (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds orthogonal_constant_function_under_auxiliary_hypotheses diophantine_approximation_existence_holds log_product_bound_via_six_times_product
      lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp
          submodule_height_bound_holds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
    integral_scaling_property

theorem orthogonal_existence_with_constant_polynomial_system_degree_bounds : orthogonal_existence_with_constant_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, orthogonal_constant_via_composite_bound n R d t hn⟩

theorem orthogonal_bound_property_with_composite_stage2 : integer_orthogonal_constant_function (composite_function_stage2 derived_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo
    two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two factorial_quadratic_bound) :=
  diophantine_representation_extended (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds orthogonal_constant_function_under_auxiliary_hypotheses diophantine_approximation_existence_holds log_product_bound_via_six_times_product
      lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp
          submodule_height_bound_holds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
    integral_scaling_property main_theorem_part3_instance galois_extension_discriminant_bound_via_factorial
    height_invariant_under_ring_hom_polynomial_system_degree_bounds_3 height_invariant_under_automorphism_polynomial_system_degree_bounds_3 integer_orthogonal_vector_bound_polynomial_system_degree_bounds_3

theorem base_proposition_a_orthogonal_existence : integer_orthogonal_existence_with_constant_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, orthogonal_bound_property_with_composite_stage2 n R d t hn⟩

theorem derived_proposition_a_simplified_orthogonal_pair : simplified_orthogonal_constant_pair (composite_function_stage1 derived_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo
    two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) four_pow_n_times_n_plus_one_sq :=
  explicit_bound_from_heights (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds final_namespace_assembly diophantine_approximation_existence_holds log_product_bound_via_six_times_product
      lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp
          opaque_main_result_polynomial_system_degree_bounds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3
    degree_function_property integral_scaling_property main_result_height_axioms_conjunction

theorem base_proposition_b_simplified_orthogonal_existence : simplified_orthogonal_existence_height_and_lattice_definitions_2 :=
  ⟨four_pow_n_times_n_plus_one_sq, fun n R d t hn => ⟨_, derived_proposition_a_simplified_orthogonal_pair n R d t hn⟩⟩

theorem derived_proposition_b_uniform_separate_height_bound : uniform_separate_height_bound (composite_function_stage1 auxiliary_five_arg_nat_bound six_times_product_bound
    (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two) four_pow_n_times_n_n_plus_one :=
  diophantine_approximation_bound_polynomial_system_degree_bounds (main_approximation_via_auxiliary_nat_function) abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_2 refined_height_bound_explicit_instance diophantine_approximation_existence_holds
      log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result
          span_equality_bound_via_cubic_exp opaque_main_result_polynomial_system_degree_bounds
    orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property integral_scaling_property

theorem base_proposition_c_separate_height_existence : exists_separate_height_bound_height_and_lattice_definitions_2 :=
  ⟨four_pow_n_times_n_n_plus_one, fun n R d t hn => ⟨_, derived_proposition_b_uniform_separate_height_bound n R d t hn⟩⟩

theorem unary_opaque_applied_uniform_height_bound : uniform_height_bound_height_and_lattice_definitions_2 (composite_degree_bound_polynomial_system_degree_bounds) :=
  combined_approximation_bound_polynomial_system_degree_bounds (main_approximation_via_auxiliary_nat_function) abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_2 refined_height_bound_explicit_instance diophantine_approximation_existence_holds
      log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result
          span_equality_bound_via_cubic_exp opaque_main_result_polynomial_system_degree_bounds
    orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property integral_scaling_property main_result_height_axioms_conjunction

theorem base_proposition_d_height_existence : exists_height_bound_height_and_lattice_definitions_2 := fun n R d t hn => ⟨_, unary_opaque_applied_uniform_height_bound n R d t hn⟩

theorem uniform_height_bound_applied_to_composition : uniform_height_bound_height_and_lattice_definitions_3 (helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound
    (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two) :=
  refined_approximation_bound (main_approximation_via_auxiliary_nat_function) abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_2 main_propositional_implication_instance diophantine_approximation_existence_holds
      log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result
          span_equality_bound_via_cubic_exp integral_scaling_property
    opaque_number_field_submodule_result

theorem height_bound_existence_polynomial_system_degree_bounds : height_bound_exists_height_and_lattice_definitions := fun n d t hn => ⟨_, uniform_height_bound_applied_to_composition n d t hn⟩

theorem computable_bound_family_applied_to_nested_expression : computable_bound_family (bound_A_shifted (helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo
    two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two)) :=
  computable_bound_family_shifted (uniform_height_bound_applied_to_composition) sum_zero_vector_height_bound_instance
      height_drop_coordinate_bound_polynomial_system_degree_bounds discriminant_log_identity_main_result
    main_theorem_instance

theorem discriminant_height_bound_existence_polynomial_system_degree_bounds : discriminant_height_bound_exists := fun n d t hn => ⟨_, computable_bound_family_applied_to_nested_expression n d t hn⟩

theorem uniform_dual_height_bound_applied : uniform_dual_height_bound (combined_bound_height_and_lattice_definitions (composite_degree_bound_polynomial_system_degree_bounds) degree_bound_coeff) :=
  of_conditions_polynomial_system_degree_bounds (unary_opaque_applied_uniform_height_bound) witt_vector_degree_bound_property nonneg_discriminant_property_theorem
      nonvanishing_rows_of_independent_column_matrix main_theorem_instance

theorem dual_height_bound_existence_polynomial_system_degree_bounds : dual_height_bound_exists := fun n q d t hn => ⟨_, uniform_dual_height_bound_applied n q d t hn⟩

end

theorem combined_degree_bound_is_computable_polynomial_system_degree_bounds : Computable number_field_height_witt.combined_degree_bound_number_field_height_witt := weak_weight_structure.computability_of_combined_degree_bound_holds weak_weight_structure.primrec2_pow_primitive_recursive_computability_2
    weak_weight_structure.primcodable_arithmetic_closure_proof

theorem composed_tower_bound_is_computable : Computable (composed_bound tower_bound_multivariate_polynomial_homogeneous
    number_field_height_witt.combined_degree_bound_number_field_height_witt) :=
  show Computable
      fun k => (tower_bound_multivariate_polynomial_homogeneous (number_field_height_witt.combined_degree_bound_number_field_height_witt k) + 1) *
        (number_field_height_witt.combined_degree_bound_number_field_height_witt k + 1) from
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (tower_bound_primrec_multivariate_polynomial_homogeneous.to_comp.comp combined_degree_bound_is_computable_polynomial_system_degree_bounds) (computable_const_nat_bounded_height_framework 1)) (computable_add_bounded_height_framework combined_degree_bound_is_computable_polynomial_system_degree_bounds
        (computable_const_nat_bounded_height_framework 1))

theorem computable_choose_two_on_triple : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (computable_mul_bounded_height_framework Computable.fst (computable_nat_sub_height_and_lattice_definitions Computable.fst (computable_const_nat_bounded_height_framework 1))) (computable_const_nat_bounded_height_framework 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_six_times_product_bound_triple : Computable fun p : ℕ × ℕ × ℕ => six_times_product_bound p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 6) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2))
      (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2)))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (computable_const_nat_bounded_height_framework 2)))

theorem computable_exp_poly_linear_combo_composition_triple :
    Computable fun p : ℕ × ℕ × ℕ => exp_poly_linear_combo two_d_times_d_plus_one p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_nat_bounded_height_framework 2) Computable.fst) Computable.fst) (computable_pow_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 2)))
      (computable_mul_bounded_height_framework Computable.fst (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (Computable.snd.comp Computable.snd))
        (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_nat_bounded_height_framework 1))))

theorem computable_cubic_exp_bound_via_product_triple : Computable fun p : ℕ × ℕ × ℕ => cubic_exp_bound six_times_product_bound p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * six_times_product_bound p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework Computable.fst computable_six_times_product_bound_triple)
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 16) (computable_add_bounded_height_framework (computable_pow_bounded_height_framework (Computable.fst.comp Computable.snd) Computable.fst)
          (computable_const_nat_bounded_height_framework 1)))
        (computable_pow_bounded_height_framework (computable_const_nat_bounded_height_framework 2) Computable.fst)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 3)))

theorem computable_degree_bound_coeff_pair : Computable fun p : ℕ × ℕ => degree_bound_coeff p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_factorial_height_and_lattice_definitions_2 (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 1)))) (computable_pow_bounded_height_framework Computable.snd
        (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 2)))

theorem computability_two_d_plus_two : Computable two_d_plus_two :=
  show Computable fun d : ℕ => 2 * d + 2 from computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) Computable.id) (computable_const_nat_bounded_height_framework 2)

theorem computability_factorial_quadratic_bound : Computable factorial_quadratic_bound :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_pow_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 Computable.id) (computable_const_nat_bounded_height_framework 2)))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_factorial_height_and_lattice_definitions_2 Computable.id)) (computable_pow_bounded_height_framework Computable.id (computable_const_nat_bounded_height_framework 2)))
        (computable_add_bounded_height_framework Computable.id (computable_const_nat_bounded_height_framework 2)))

theorem computable_third_projection_on_triple : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computable_auxiliary_nat_function_five_tuple :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => auxiliary_five_arg_nat_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  five_arg_computable_instance_inhabited _ five_argument_degree_bound composed_tower_bound_is_computable five_arg_function_computability_main

theorem computable_derived_nat_function_five_tuple :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => derived_five_arg_nat_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  computable_add_bounded_height_framework (computable_compose5 (C := auxiliary_five_arg_nat_bound) computable_auxiliary_nat_function_five_tuple Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computable_const_nat_bounded_height_framework 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_add_bounded_height_framework (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computable_const_nat_bounded_height_framework 1)))

theorem computable_nested_composition_triple :
    Computable fun p : ℕ × ℕ × ℕ => helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo
        two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound) two_d_plus_two p.1 p.2.1 p.2.2 :=
  computable_composition_seven (Cₛ := fun _ _ _ => 0) computable_auxiliary_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple
      computable_cubic_exp_bound_via_product_triple (Computable.const 0) computability_two_d_plus_two Computable.fst
    (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem computable_combined_bound_function_four_tuple :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => composite_degree_bound_polynomial_system_degree_bounds p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_composition_seven computable_auxiliary_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple computable_cubic_exp_bound_via_product_triple computable_third_projection_on_triple
        computability_two_d_plus_two Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (four_pow_n_times_n_n_plus_one_computable.comp Computable.fst)

theorem computable_orthogonal_constant_implies_opaque_prop_a : computable_orthogonal_constant :=
  computability_main_theorem computable_derived_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple computable_cubic_exp_bound_via_product_triple
      computable_third_projection_on_triple computability_two_d_plus_two (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds orthogonal_constant_function_under_auxiliary_hypotheses
    diophantine_approximation_existence_holds log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3
        minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp submodule_height_bound_holds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
            integral_scaling_property

theorem computable_function_exists_implies_opaque_prop_b : computable_function_exists :=
  computability_extended_theorem computable_derived_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple computable_cubic_exp_bound_via_product_triple
      computable_third_projection_on_triple
      computability_two_d_plus_two computability_factorial_quadratic_bound (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds
          orthogonal_constant_function_under_auxiliary_hypotheses
    diophantine_approximation_existence_holds log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3
        minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp submodule_height_bound_holds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
            integral_scaling_property
    main_theorem_part3_instance galois_extension_discriminant_bound_via_factorial height_invariant_under_ring_hom_polynomial_system_degree_bounds_3
        height_invariant_under_automorphism_polynomial_system_degree_bounds_3
    integer_orthogonal_vector_bound_polynomial_system_degree_bounds_3

theorem computable_simplified_orthogonal_constants_implies_opaque_prop_c : computable_simplified_orthogonal_constants :=
  computable_bound_existence_polynomial_system_degree_bounds computable_derived_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple computable_cubic_exp_bound_via_product_triple
      computable_third_projection_on_triple computability_two_d_plus_two (main_height_bound_via_derived_nat_function) is_polynomial_system_degree_bounds final_namespace_assembly
    diophantine_approximation_existence_holds log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3
        minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp opaque_main_result_polynomial_system_degree_bounds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3
            degree_function_property integral_scaling_property
    main_result_height_axioms_conjunction

theorem computable_height_bound_exists_implies_opaque_prop_d : computable_height_bound_exists_height_and_lattice_definitions_2 :=
  computable_height_bound_exists_fifteen_hypotheses computable_auxiliary_nat_function_five_tuple computable_six_times_product_bound_triple computable_exp_poly_linear_combo_composition_triple computable_cubic_exp_bound_via_product_triple
      computable_third_projection_on_triple computability_two_d_plus_two (main_approximation_via_auxiliary_nat_function) abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_2
    refined_height_bound_explicit_instance diophantine_approximation_existence_holds log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3
        determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp opaque_main_result_polynomial_system_degree_bounds
            orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
    integral_scaling_property

theorem computable_height_bound_implies_opaque_prop_e : computable_height_bound_height_and_lattice_definitions_2 :=
  ⟨fun p => composite_degree_bound_polynomial_system_degree_bounds p.1 p.2.1 p.2.2.1 p.2.2.2, computable_combined_bound_function_four_tuple, unary_opaque_applied_uniform_height_bound⟩

theorem computable_uniform_height_bound_exists_implies_opaque_prop_f : computable_uniform_height_bound_exists :=
  ⟨fun p => helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound six_times_product_bound)
      two_d_plus_two p.1 p.2.1 p.2.2, computable_nested_composition_triple, uniform_height_bound_applied_to_composition⟩

theorem exists_computable_bound_implies_opaque_prop_g : exists_computable_bound_height_and_lattice_definitions :=
  ⟨fun p => bound_A_shifted (helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound
      six_times_product_bound)
      two_d_plus_two) p.1 p.2.1 p.2.2,
    computable_add_bounded_height_framework (computable_triple_apply_height_and_lattice_definitions (C := helper_composition_with_zero_function auxiliary_five_arg_nat_bound six_times_product_bound (exp_poly_linear_combo two_d_times_d_plus_one) (cubic_exp_bound
        six_times_product_bound) two_d_plus_two) (computable_nested_composition_triple) Computable.fst
        (Computable.fst.comp Computable.snd)
        (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (computable_const_nat_bounded_height_framework 1)) (computable_add_bounded_height_framework computable_choose_two_on_triple (computable_const_nat_bounded_height_framework 1))))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) Computable.fst) Computable.fst),
    computable_bound_family_applied_to_nested_expression⟩

set_option maxHeartbeats 2000000 in
theorem computable_binary_implies_uniform_dual_bound {C_c : ℕ → ℕ → ℕ} (hP : main_inequality_property_height_and_lattice_definitions C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    computable_uniform_dual_bound_exists := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => composite_degree_bound_polynomial_system_degree_bounds p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_compose4 (C := composite_degree_bound_polynomial_system_degree_bounds) computable_combined_bound_function_four_tuple Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_nat_bounded_height_framework 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_nat_bounded_height_framework 2) (computable_add_bounded_height_framework (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computable_const_nat_bounded_height_framework 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_const_nat_bounded_height_framework 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (composite_degree_bound_polynomial_system_degree_bounds p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => combined_bound_height_and_lattice_definitions composite_degree_bound_polynomial_system_degree_bounds C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold combined_bound_height_and_lattice_definitions; rfl
  exact ⟨_, hM', of_conditions_polynomial_system_degree_bounds unary_opaque_applied_uniform_height_bound hP nonneg_discriminant_property_theorem nonvanishing_rows_of_independent_column_matrix
      main_theorem_instance⟩

theorem computable_uniform_dual_bound_exists_proof : computable_uniform_dual_bound_exists := computable_binary_implies_uniform_dual_bound witt_vector_degree_bound_property computable_degree_bound_coeff_pair

end

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
