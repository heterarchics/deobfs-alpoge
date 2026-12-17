import Proofs.algebraic_independence_derivations
import Proofs.sharp_mordell_height

namespace valuation_height_bounds_4.derivation_height_main
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances

private theorem poly_house_condition_with_tower_bound : good_function_structure_probabilistic_independence_bounds (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq) :=
  (extend_indep_same_field E.e_base_sequence block_size_eq finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1

private theorem iterate_compatibility (i j k : ℕ) (h : i + j = k) :
    level_relation i (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[k] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) :=
  ⟨poly_house_condition_with_tower_bound.iterate_pair_distinct j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem linear_error_bound_holds : linear_error_bound := by
  have boolean_component_weight : defined_nat_function_instance = bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq) := rfl
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds defined_nat_function_instance := by rw [boolean_component_weight]; exact poly_house_condition_with_tower_bound.iterate_pair_distinct 7
  have hsize : size_bound_class.entropy_admissibility defined_nat_function_instance := by rw [boolean_component_weight]; exact triple_lift_preserves_property _ _ (iterate_compatibility 3 4 7 rfl)
  have hquot : height_bound_from_witness (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) :=
    lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (level_relation.lift (i := 0) (iterate_compatibility 1 5 6 rfl))
  have h_entropy_admissible_2 : size_bound_class.entropy_admissibility (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) := triple_lift_preserves_property _ _ (iterate_compatibility 3 3 6 rfl)
  have hlift : Lift (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence block_size_eq)) defined_nat_function_instance :=
    by rw [boolean_component_weight]; exact level_relation.lift (i := 0) (iterate_compatibility 1 6 7 rfl)
  have log_height_rational_bound : Field.field_height_bound_field_extension_transfer defined_nat_function_instance := Field.field_prop_lift_preserves_height_bound _ _ hlift h_entropy_admissible_2 hquot
  have hlift' : Lift defined_nat_function_instance (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition defined_nat_function_instance) :=
    level_relation.lift (i := 0) ⟨cone_satisfaction, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact linear_error_bound.main_result_algebraic_independence_derivations_2 derivation_logarithmic_matrix.dual_exists_main derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2
    (height_bound_implication_chain.implication_chain_step_twelve _ _ hlift' hsize log_height_rational_bound auxiliary_height_bound_multivariable_applied)

end valuation_height_bounds_4.derivation_height_main
