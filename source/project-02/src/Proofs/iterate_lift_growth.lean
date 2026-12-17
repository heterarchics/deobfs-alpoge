import Proofs.graph_growth_property
import Proofs.composed_growth_height_bound

namespace bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence

open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_3.derivations_and_power_series_independence

private theorem iterate_composition_iterate_lift_growth_properties (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[m] (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[n] H) b = bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[m + n] H b :=
  congrFun (Function.iterate_add_apply bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition m n H).symm b

private theorem poly_house_condition_with_tower_bound : good_function_structure_probabilistic_independence_bounds (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) :=
  (fst_of_fin_prod E.e_base_sequence combined_degree_bound_bounded_height_framework finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1

private theorem iterated_map_bound_iterate_lift_growth_properties {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[3 + n] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) b ≤ G' b) :
    has_nat_size.entropy_admissibility G' :=
  triple_lift_preserves_property_holds (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[n] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) G' ⟨poly_house_condition_with_tower_bound.iterate_pair_distinct n, fun b => (iterate_composition_iterate_lift_growth_properties 3 n _ b).trans_le (h b)⟩

theorem growth_property_of_base_function : lift_chain_structure defined_nat_function_instance has_nat_size.entropy_admissibility :=
  fun G' h => iterated_map_bound_iterate_lift_growth_properties (n := 4) G' h

private theorem sixth_iterate_lift (G' : ℕ → ℕ) (h : ∀ b, defined_nat_function_instance b ≤ G' b) :
    Lift (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) G' :=
  level_relation.lift (i := 0) ⟨poly_house_condition_with_tower_bound.iterate_pair_distinct 6, fun b => (iterate_composition_iterate_lift_growth_properties (0 + 1) 6 _ b).trans_le (h b)⟩

theorem field_growth_property : lift_chain_structure defined_nat_function_instance Field.field_nonvanishing_polynomial :=
  fun G' h => Field.field_prop_lift_preservation _ G' (sixth_iterate_lift G' h) (iterated_map_bound_iterate_lift_growth_properties (n := 3) _ fun b => le_of_eq rfl)

theorem field_growth_property_alt : lift_chain_structure defined_nat_function_instance Field.field_integral_bound :=
  fun G' h => Field.field_prop_lift_preserves_integral_bound _ G' (sixth_iterate_lift G' h) (iterated_map_bound_iterate_lift_growth_properties (n := 3) _ fun b => le_of_eq rfl)

theorem fourth_iterate_relation : level_relation 4 defined_nat_function_instance (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance) :=
  ⟨poly_house_condition_for_nat_function, fun _ => le_rfl⟩

theorem fourth_iterate_computable_pair :
    height_bound_with_degree_split (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance) (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance)) :=
  graph_growth_bound fourth_iterate_relation growth_property_of_base_function Field.existence_of_field_extension_field_extension_transfer
    Field.main_result_172 (Field.field_jacobian_from_base_theorem derivation_logarithmic_matrix.dual_exists_theorem derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2)
    field_growth_property field_growth_property_alt bounded_height_framework.sharp_mordell_instances.auxiliary_height_bound_multivariable_applied

theorem associated_function_property : height_upper_bound_statement (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance)) :=
  graph_property_weaker_hypotheses (G' := bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance) fourth_iterate_relation growth_property_of_base_function
    Field.main_result_172 bounded_height_framework.sharp_mordell_instances.auxiliary_height_bound_multivariable_applied

theorem fourth_iterate_computability :
    Computable (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance) ∧ Computable₂ (shifted_bound_function_algebraic_independence_bounding (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] defined_nat_function_instance)) :=
  ⟨computable_iterate_derivations_and_power_series_independence computability_preservation_result bounded_height_framework.sharp_mordell_instances.defined_function_computable_with_property.1 4,
    computable_two_argument (computable_iterate_derivations_and_power_series_independence computability_preservation_result bounded_height_framework.sharp_mordell_instances.defined_function_computable_with_property.1 4)⟩

theorem main_height_bound_result_iterate_lift_growth_properties : main_height_bound_statement_derivations_and_power_series_independence :=
  theorem_derivations_and_power_series_independence_2 _ _ fourth_iterate_computable_pair

theorem auxiliary_height_bound_result : auxiliary_height_bound_statement_derivations_and_power_series_independence :=
  theorem_derivations_and_power_series_independence_3 _ associated_function_property

end bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence
