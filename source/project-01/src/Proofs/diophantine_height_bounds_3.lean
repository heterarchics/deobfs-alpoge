import Proofs.height_bound_conjectures_lattice
import Proofs.torsion_height_bounds_2

set_option autoImplicit false

namespace diophantine_height_inequalities
open bounded_height_framework_2.additive_point_functor

theorem tower_growth_bound_iteration : polynomial_height_and_nat_abs_sum fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, diophantine_approximation_height_bounds.is_scalar_tower_map 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := conjecture_A_instance bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.degree_function_properties_hold _ is_height_bound_conjectures_and_lattice_reduction_2
  simp only [three] at h
  exact h

theorem bounded_height_annihilator_conjecture_diophantine_height_inequalities_2 : bounded_torsion_cardinality := bounded_height_annihilator_conjecture_diophantine_height_inequalities_3 tower_growth_bound_iteration

theorem special_torsion_cardinality_holds : special_torsion_cardinality := special_torsion_cardinality_bound tower_growth_bound_iteration

theorem elliptic_curve_torsion_bound_holds : elliptic_curve_torsion_bound_diophantine_height_inequalities_3 := elliptic_curve_torsion_bound_diophantine_height_inequalities_2 tower_growth_bound_iteration

theorem height_lower_bound_holds : height_lower_bound_diophantine_height_inequalities := height_lower_bound_for_non_periodic tower_growth_bound_iteration

end diophantine_height_inequalities
