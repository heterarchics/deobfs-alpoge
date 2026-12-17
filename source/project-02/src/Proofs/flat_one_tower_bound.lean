import Proofs.flat_tower_height_bound
import Proofs.infinite_place_house_bound
import Proofs.witt_vector_rename
import Proofs.witt_coeff_rename
import Proofs.shear_substitution_degree
import Proofs.flat_discriminant_house_bound
import Proofs.polynomial_weight_degree
import Proofs.flat_polar_statement
import Proofs.infinite_place_height_bounds
import Proofs.ideal_pow_valuation
import Proofs.place_valuation_height
import Proofs.argmax_valuation_helpers
import Proofs.flat_one_conditions
import Proofs.cardinality_order_bounds
import Proofs.iterated_degree_bound_2
import Proofs.computable_diophantine_approx
import Proofs.bounded_approximation_positive
import Proofs.minkowski_lattice_existence
import Proofs.division_approximation_transfer

namespace bounded_height_framework.Flat.One
open bounded_height_framework.algebraic_number_theory_minkowski

theorem seq_elem : valuation_subring_axioms where
  line := infinite_place_structure_instance
  extend := opaque_instance_2
  first := polynomial_map_compatibility_implies_omega_membership
  second := main_flat_result
  values := flat_final_implication_chain_result
  formula := main_result_190
  sufficient_conditions_for_compatible_extension := flat_one_polar_statement_holds
  base := bounded_approximation_to_existence
  finite := flat_prop_chain_implication
  infinite := flat_prop_chain_main_result
  tensor_add_subgroup_closure := flat_height_summation_holds
  cover := flat_one_instance
  slope := holds_flat_one_main

theorem flat_one_derived_tower_bound (bound_with_fin_indices : flatness_condition_prop) (h : flat_structure_flatness_system_polynomials_and_solution_existence) (theorem_b_approximate_element_in_ideal : paired_orthogonality.flat_prop_approx_implies_approx_with_height_bound) :
    flat_tower_bound :=
  flat_one_degree_bound_from_order flat_one_iterated_degree_bound (flat_one_main_bound h seq_elem theorem_b_approximate_element_in_ideal main_result_approximation_property bounded_approximation_secondary_result division_approximation_from_opaque
    (height_bound_framework.step_case.computable_approximation_triple 3) (fun n hn => le_trans (by omega) (Nat.le_mul_of_pos_right (12000 * n)
      (pow_pos (by unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates; omega) 2))) bound_with_fin_indices)

end bounded_height_framework.Flat.One
