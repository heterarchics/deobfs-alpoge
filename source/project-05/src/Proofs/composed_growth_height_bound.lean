import Proofs.sharp_mordell_height
import Proofs.parametrized_height_bounds
import Proofs.height_growth_bound
import Proofs.degree_tightness_bounds
import Proofs.height_bound_monotone
import Proofs.algebraic_independence_height

namespace bounded_height_framework.sharp_mordell_instances

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def bound_function_1 : ℕ → ℕ := iterated_99_composition defined_nat_function_instance

theorem poly_house_condition_for_nat_function : good_function_structure_probabilistic_independence_bounds defined_nat_function_instance :=
  (extend_indep_same_field E.e_base_sequence block_size_eq finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1.iterate_pair_distinct 7

theorem combined_property_of_composed_function : parametrized_height_bounds.height_bound_with_error_term_parametrized_height_bounds_2 bound_function_1 (shifted_bound_function_algebraic_independence_bounding bound_function_1) := by
  have hH := (extend_indep_same_field E.e_base_sequence block_size_eq finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1
  have hle : ∀ b, iterated_99_composition (iterated_99_composition^[3] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) b ≤ defined_nat_function_instance b := by
    intro b
    rw [← Function.iterate_succ_apply' iterated_99_composition 3 (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)]
    exact hH.iterate_f_omega_monotone 4 3 b
  have hS : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 defined_nat_function_instance :=
    parametrized_height_bounds.iterated_growth_bound_parametrized_height_bounds_2 triple_lift_preserves_property lift_preserves_height_bound_algebraic_independence_bounding_3 Field.field_prop_lift_preservation parametrized_height_bounds.property_implies_height_bound
      parametrized_height_bounds.main_theorem_lift_preserves_height_bound_2 hH defined_nat_function_instance hle
  have left_kernel_of_one_minus_eps : level_relation (0 + 1) defined_nat_function_instance bound_function_1 := by
    refine ⟨poly_house_condition_for_nat_function, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold bound_function_1; rfl)
  exact parametrized_height_bounds.lift_preserves_height_bound_error_main defined_nat_function_instance bound_function_1 (level_relation.lift left_kernel_of_one_minus_eps) hS opaque_property_5_applied_to_defined_nat_function

theorem simplified_height_bound_holds_sharp_mordell_instances : diophantine_approximation_height_bounds.algebraic_independent_lower_bound :=
  parametrized_height_bounds.height_bound_implies_simplified_height_bound _ _ combined_property_of_composed_function

end bounded_height_framework.sharp_mordell_instances
