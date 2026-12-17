import Proofs.sharp_mordell_height
import Proofs.growth_function_transfer
import Proofs.computable_iterated_composition

namespace valuation_height_bounds_4.matrix_filtration_data
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

noncomputable def defined_natural_function_via_opaque_constructor : ℕ → ℕ := iterated_99_composition bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance

theorem defined_natural_function_is_computable : Computable defined_natural_function_via_opaque_constructor :=
  computability_preservation_result _ sharp_mordell_instances.defined_function_computable_with_property.1

theorem poly_house_condition_for_nat_function : good_function_structure_probabilistic_independence_bounds bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance := by
  have base := (extend_indep_same_field E.e_base_sequence combined_degree_bound_bounded_height_framework finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1
  have step : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (growth_hierarchy_axioms_holds _ ih).2.2.1
  exact step 7

theorem function_satisfies : unconditional_height_bound_implicit_height_bound_framework defined_natural_function_via_opaque_constructor := by
  have h_level_relation : level_relation 1 sharp_mordell_instances.defined_nat_function_instance defined_natural_function_via_opaque_constructor :=
    ⟨poly_house_condition_for_nat_function, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : auxiliary_height_bound_multivariable sharp_mordell_instances.defined_nat_function_instance fun g d => sharp_mordell_instances.defined_nat_function_instance (g + d) := by
    have h := sharp_mordell_instances.auxiliary_height_bound_multivariable_applied
    unfold shifted_bound_function_algebraic_independence_bounding at h
    exact h
  exact (growth_function_transfer h_level_relation).1 frames

end valuation_height_bounds_4.matrix_filtration_data
