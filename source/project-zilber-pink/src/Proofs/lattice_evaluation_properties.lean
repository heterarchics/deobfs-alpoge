import Proofs.poly_approximation_growth
import Proofs.matrix_cover_decomp
import Proofs.number_field_height_bounds

set_option autoImplicit false

namespace good_triples_height.G
open matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.G

theorem property_holds_for_20 (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : H.number_field_height_bound_height_growth_bounds_2 (iterated_power_tower_bounded_height_finiteness 20) :=
  growth_bound_implies_property_euler_bound_properties p1 (bounded_height_framework.number_field_height.conjecture_A_instance bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.degree_function_properties_hold _ bounded_height_framework.number_field_height.is_height_bound_conjectures_and_lattice_reduction_2) fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    have e : ∀ x, diophantine_approximation_height_bounds.sub_fin_succ 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) one_point_weighted_sum_probabilistic_independence_bounds
    beta_reduce
    rw [e]
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.rational_num_bound

theorem property_holds_euler_bound_properties_2 (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) : H.height_bound_algebraic_values := fun g M l R f =>
  have hM : M ≤ R := (E_geq_R_monotone_lower_bound 95 M).trans f.1
  (number_field_height_bounds.height_bound_with_explicit_constant h0 (l.product_with_multiplier.mono hM) f.2 l.1 hM (l.relation_energy_divides_M (N.factorial_bound_is_positive _ g)
    (up (le_E4 bounded_by_iterate_99_nested_size (OpSubgroupStructure.tower_one_lower_bound g) (Nat.le_add_right _ _) (constant_99_pow4_le_E1 (OpSubgroupStructure.tower_one_lower_bound g)))))).mono (up le_rfl)

theorem full_rank_square_matrix_invertible (h : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.condition_valuation_and_root_space_property 7) : H.product_in_number_field := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end good_triples_height.G
