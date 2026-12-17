import Proofs.diophantine_approximation_2
import Proofs.weierstrass_height_bounds_4
import Proofs.iterate_max_bound
import Proofs.matrix_height_bounds

namespace bounded_height_framework.recursive_bound_theorems.computable_bound_functions

open valuation_height_bounds_4 diophantine_approximation_bounds_3 derived_bound_compositions

def septic_bound_parameter_tuple (_ : Unit) :=
  (cubic_bound_K, septic_bound_K, explicit_septic_bound_K,
    scaled_septic_bound_K, linear_bound_K, quadratic_bound_K,
    exponential_bound_K, helper_A_seven_times_plus_twelve, helper_C_seven_times_plus_seventy_two,
    helper_A_two_times_plus_twelve, helper_C_two_times_plus_fifteen, helper_A_base_case)

def tuple_a (_ : Unit) :=
  (computable_height_bounds_2.scaled_a_d49, computable_height_bounds_2.iterated_composition_a_bound, computable_height_bounds_2.composed_offset_a_bound,
    computable_height_bounds_2.composed_scaled_a_binary_bound, computable_height_bounds_2.offset_a_d0, computable_height_bounds_2.composed_scaled_a_bound,
    computable_height_bounds_2.bounding_expression_definition, computable_height_bounds_2.unbounded_search_a_bound, computable_height_bounds_2.bounded_search_a_bound,
    computable_height_bounds_2.scaled_a_d3, explicit_height_bound_valuation_height_bounds_5, degree_bound_formula_valuation_height_bounds_5)

def tuple_b (_ : Unit) :=
  (bound_scaled_by_g, combined_bound_K_B, construct_N_from_K,
    bound_d_plus_one_times_sum, threshold_K_c, final_bound_valuation_height_bounds_5_4,
    combined_bound_valuation_height_bounds_5_2, multiplicity_bound_valuation_height_bounds_5, height_count_bound_valuation_height_bounds_5,
    algebraic_height_bounds.derived_bound_function_at_nine, algebraic_height_bounds.iterated_bound_from_four_arg_function, algebraic_height_bounds.defined_natural_function_composition)

def tuple_c (_ : Unit) :=
  (residue_field_derivations.recursive_bound_expression, residue_field_derivations.specialized_bound_at_zero, residue_field_derivations.aux_with_k_parameter,
    residue_field_derivations.unit_dimension_bound, explicit_bound_from_K, threshold_bound_valuation_height_bounds_5,
    exponential_bound_valuation_height_bounds_5, explicit_resultant_bound_formula, threshold_K_E,
    bounding_function_from_kernel, threshold_n0_def, liouville_constant_formula)

def tuple_d (_ : Unit) :=
  (threshold_K_c_seven, cumulative_kappa_sum, prime_factor_bound_coefficient,
    exponent_bound_for_power, smooth_bound_coefficient, denominator_bound_formula,
    reindex_bound_function, recursive_bound_step_valuation_height_bounds_5, quadratic_bound_valuation_height_bounds_5,
    combined_bound_valuation_height_bounds_5_3, height_conjectures_and_cross_ratio.equal_sums_powers_main.degree_bound_formula_height_bound_framework_5, polynomial_bound_primitive_recursive.composite_bound_polynomial_bound_primitive_recursive)

def singleton_2 (_ : Unit) :=
  (polynomial_bound_primitive_recursive.tower_bound_polynomial_bound_primitive_recursive)

theorem computable_triple_fn :
    Computable fun p : ℕ × ℕ × ℕ => exponential_bound_diophantine_approximation_bounds_6 p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (squarefree_value_density_3.equal_sums_powers_main.computability_of_opaque_functions.2.1.comp .fst (Computable.snd.comp .snd))

theorem computable_quad_fn_a :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => compose_DCA_with_A_derived_bound_compositions p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_from_computable_two solution_encoding_type.helper_fn_d_n_is_primrec2.to_comp

theorem computable_quad_fn_b :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => four_arg_nat_fn_via_composition p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_variant_from_computable_two solution_encoding_type.helper_fn_d_n_alt_is_primrec2.to_comp

theorem computability_of_composed_bound_function : Computable (algebraic_height_bounds.derived_bound_function_at_nine compose_DCA_with_A_derived_bound_compositions) :=
  (algebraic_height_bounds.computable_four_arg_implies_computable_lifts computable_quad_fn_a).2.1

theorem computability_of_composed_natural_function : Computable (algebraic_height_bounds.defined_natural_function_composition four_arg_nat_fn_via_composition) :=
  (algebraic_height_bounds.computable_four_arg_implies_computable_lifts computable_quad_fn_b).1

theorem computable_five_arg_fn :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      residue_field_derivations.aux_with_k_parameter exponential_bound_diophantine_approximation_bounds_6 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (residue_field_derivations.computability_of_derived_functions_holds _ computable_triple_fn).1

theorem computable_six_arg_fn :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      residue_field_derivations.recursive_bound_expression four_arg_nat_fn_via_composition x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  residue_field_derivations.computable_X0_from_C_holds _ computable_quad_fn_b

theorem computable_valuation_height_bounds_5 : Computable (explicit_septic_bound_K solution_encoding_type.helper_fn_n) :=
  (instance_valuation_height_bounds_5_2 _ solution_encoding_type.helper_fn_n_is_primrec.to_comp).2.2.1

theorem computable_fn_composition : Computable₂ (helper_C_seven_times_plus_seventy_two solution_encoding_type.helper_fn_d_n_alt) :=
  (computable_binary_function_preserves_computability_valuation_height_bounds_5_3 _ solution_encoding_type.helper_fn_d_n_alt_is_primrec2.to_comp).2.1

end bounded_height_framework.recursive_bound_theorems.computable_bound_functions
