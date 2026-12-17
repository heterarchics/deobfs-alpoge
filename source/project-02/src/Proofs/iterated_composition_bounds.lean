import Proofs.transcendence_setup
import Proofs.iterate_lift_growth
import Proofs.composed_growth_height_bound
import Proofs.algebraic_independence_lift_bounds
import Proofs.degree_valuation_monotonicity
import Proofs.degree_height_monotonicity

namespace valuation_height_bounds_3.derivation_height_main
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances bounded_height_framework.recursive_bound_theorems.derivations_and_power_series_independence

private theorem poly_house_condition_with_tower_bound : good_function_structure_probabilistic_independence_bounds (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) :=
  (fst_of_fin_prod E.e_base_sequence combined_degree_bound_bounded_height_framework finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation).1

private theorem iterate_compatibility (i j k : ℕ) (h : i + j = k) :
    level_relation i (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[k] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) :=
  ⟨poly_house_condition_with_tower_bound.iterate_pair_distinct j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem lift_iterate_dominated {G' : ℕ → ℕ} (h : ∀ b, bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition defined_nat_function_instance b ≤ G' b) : Lift defined_nat_function_instance G' :=
  have left_kernel_of_one_minus_eps : Lift defined_nat_function_instance (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition defined_nat_function_instance) :=
    level_relation.lift (i := 0) ⟨poly_house_condition_for_nat_function, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨poly_house_condition_for_nat_function, fun b => (left_kernel_of_one_minus_eps.2 b).trans (h b)⟩

theorem eventually_dominated_iterated_composition : lift_chain_structure (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition defined_nat_function_instance) hypotheses := by
  intro G' h
  have frame_derivative_formula : defined_nat_function_instance = bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[7] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) := rfl
  have hle : ∀ b, defined_nat_function_instance b ≤ G' b := fun b => (poly_house_condition_for_nat_function.G_le_f_omega b).trans (h b)
  have hL := lift_iterate_dominated h
  have hsize : has_nat_size.entropy_admissibility defined_nat_function_instance := growth_property_of_base_function _ fun _ => le_rfl
  have h_entropy_admissible_2 : has_nat_size.entropy_admissibility (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) := triple_lift_preserves_property_holds _ _ (iterate_compatibility 3 3 6 rfl)
  have height_witness : height_bound_from_witness (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) :=
    lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (level_relation.lift (i := 0) (iterate_compatibility 1 5 6 rfl))
  have h_lift_defined : Lift (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) defined_nat_function_instance := by
    rw [frame_derivative_formula]; exact level_relation.lift (i := 0) (iterate_compatibility 1 6 7 rfl)
  have hquot : height_bound_from_witness defined_nat_function_instance := lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ h_lift_defined
  have log_height_rational_bound : Field.field_height_bound_field_extension_transfer defined_nat_function_instance := Field.field_prop_lift_preserves_height_bound _ _ h_lift_defined h_entropy_admissible_2 height_witness
  have bounded_integral_power_and_root : parametrized_height_bounds.log_height_bounds_2 defined_nat_function_instance := parametrized_height_bounds.property_implies_height_bound _ _ h_lift_defined height_witness
  have h_point_eq : Field.field_nonvanishing_polynomial defined_nat_function_instance := field_growth_property _ fun _ => le_rfl
  exact ⟨growth_property_of_base_function G' hle, Field.main_result_172, field_growth_property G' hle,
    field_growth_property_alt G' hle, Field.field_prop_lift_preserves_height_bound _ _ hL hsize hquot, lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ hL,
    parametrized_height_bounds.property_implies_height_bound _ _ hL hquot, parametrized_height_bounds.main_theorem_lift_preserves_height_bound_2 _ _ hL hsize h_point_eq bounded_integral_power_and_root,
    constructible_set_conclusion_bundle.implication_chain_step_twelve _ _ hL hsize log_height_rational_bound auxiliary_height_bound_multivariable_applied⟩

theorem separated_iterates {i j : ℕ} (hij : i < j) :
    level_relation 1 (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] defined_nat_function_instance) (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] defined_nat_function_instance) := by
  refine ⟨poly_house_condition_for_nat_function.iterate_pair_distinct i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition i defined_nat_function_instance]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact poly_house_condition_for_nat_function.iterate_f_omega_monotone (i + 1) d b

end valuation_height_bounds_3.derivation_height_main
