import Proofs.flat_one_index_poly
import Proofs.flat_structure_bounds

namespace bounded_height_framework.Flat.One
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case

structure valuation_subring_axioms : Prop where
  line : flat_condition_a_defined
  extend : witt_rename_commute
  first : flat_implication_step
  second : flat_key_membership_statement
  values : flat_nonneg_house_bound
  formula : flat_condition_b_defined
  sufficient_conditions_for_compatible_extension : main_polar_statement
  base : flat_prop_bounded_approx_implies_main_existence
  finite : valuation_height_bounds_6
  infinite : flat_prop_chain_to_flat_main_constructions_3
  tensor_add_subgroup_closure : flat_height_summation
  cover : flat_main_implication_chain
  slope : flat_one_condition_d

theorem flat_one_main_bound (h : flat_structure_flatness_system_polynomials_and_solution_existence) (s : valuation_subring_axioms) (theorem_b_approximate_element_in_ideal : paired_orthogonality.flat_prop_approx_implies_approx_with_height_bound) (hc : approximation_property_algebraic_number_theory_minkowski)
    (hb : bounded_approximation_property_algebraic_number_theory_minkowski) (hr : division_approximation_property_algebraic_number_theory_minkowski) (cert : uniform_existence_property 3 (shifted_composite_expr 3) (half_power_of_two 3) (bound_l 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → flat_bound_property (E n) n a (B n a)) :
    flat_general_bound iterated_degree_bound_function_flat_one_main (fun t => bound_B_flatness_system_polynomials_and_solution_existence (B (order (t + 1)) (7 * fiber_card (t + 1))) (frame_degree (t + 1)) + iterated_degree_bound_function_flat_one_main t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.derivative_of_minimal_polynomial h.h_col_matrix_zero h.conductor) hb
  have form := s.formula (h.flat_condition_c_2 element (h.arch hc) (h.place hb hr)) h.map_stab
    (s.values h.ring (h.values h.ring (h.auxiliary_polynomial_pair hc)) (h.auxiliary_polynomial_pair hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (theorem_b_approximate_element_in_ideal hc)) (s.infinite hb) s.tensor_add_subgroup_closure s.sufficient_conditions_for_compatible_extension cert) _
    (fun t => bound_B_flatness_system_polynomials_and_solution_existence (B (order (t + 1)) (7 * fiber_card (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ fiber_card (t + 1) := le_max_of_le_left (by
        have : 0 < digit_weight (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end bounded_height_framework.Flat.One
