import Proofs.flat_solution_system
import Proofs.flat_approximation
import Proofs.minkowski_lattice_construction

namespace bounded_height_framework.Flat
open bounded_height_framework.algebraic_number_theory_minkowski

structure flat_structure_flatness_system_polynomials_and_solution_existence : Prop where
  ring : divisibility_ideal_closure_properties
  h_col_matrix_zero : different_kahler_vanishing
  conductor : surjective_lift_approximation_prop
  derivative_of_minimal_polynomial : secondary_implication_chain_algebraic_number_theory_minkowski_3
  element : flat_main_implication_flatness_system_polynomials_and_solution_existence
  arch : house_place_log_bounds
  place : flat_condition_a
  auxiliary_polynomial_pair : flat_condition_b
  flat_condition_c_2 : flat_condition_c
  values : flat_condition_d
  identity : ghost_witt_vector_identities
  map_stab : witt_poly_evaluation
  formula : flat_condition_e

theorem flat_structure_implies_uniform_bound (h : flat_structure_flatness_system_polynomials_and_solution_existence) (hc : approximation_property_algebraic_number_theory_minkowski) (hb : bounded_approximation_property_algebraic_number_theory_minkowski) (hr : division_approximation_property_algebraic_number_theory_minkowski) :
    uniform_bound_property_diophantine_approximation_framework_2 :=
  h.formula (h.flat_condition_c_2 (h.element (h.derivative_of_minimal_polynomial h.h_col_matrix_zero h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.auxiliary_polynomial_pair hc)) h.identity h.map_stab

namespace paired_orthogonality
structure valuation_subring_axioms : Prop where
  two : kahler_zero_implies_two_div
  loc : different_implies_local_approximation_kahler_vanishing
  second : flat_witt_polynomial_identities
  pair_to_index : homogeneity_implies_coprimality
  transfer_structure_instance_solution_search_encoding : hermitian_matrix_identities
  mono : flat_filtration_submodules
  step : height_power_bounds
  triple_from_pair : weight_degree_coverage
  base : flat_prop_bounded_approx_implies_main_existence
  choice : flat_parameter_existence
  theorem_b_approximate_element_in_ideal : flat_prop_approx_implies_approx_with_height_bound
  finite : valuation_height_bounds_6
  infinite : flat_prop_chain_to_flat_main_constructions_3
  tensor_add_subgroup_closure : flat_height_summation
  cover : flat_main_implication_chain
  slope : flat_degree_bounds

theorem flat_structure_symmetric_bound_with_growth (h : flat_structure_flatness_system_polynomials_and_solution_existence) (s : valuation_subring_axioms) (hc : approximation_property_algebraic_number_theory_minkowski) (hb : bounded_approximation_property_algebraic_number_theory_minkowski) (hr : division_approximation_property_algebraic_number_theory_minkowski)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → flat_bound_property E 2 a (B a)) :
    flat_symmetric_bound (flat_iteration_degree_bound fun a => bound_B_flatness_system_polynomials_and_solution_existence (B (5 * a ^ 2))) E :=
  have loc := s.loc h.h_col_matrix_zero
  s.slope h.map_stab (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.theorem_b_approximate_element_in_ideal hc)) (s.infinite h.ring s.two loc hb) s.tensor_add_subgroup_closure
      s.triple_from_pair (s.step s.second) s.mono)
    (s.transfer_structure_instance_solution_search_encoding s.second (s.pair_to_index s.second)) E _ hE fun a ha =>
      flat_structure_implies_uniform_bound h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end paired_orthogonality

end bounded_height_framework.Flat
