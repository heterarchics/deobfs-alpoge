import Proofs.iterate_admissibility_conjectures
import Proofs.triple_lift_iterated_bound

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.E bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity

namespace ackermann_composite_growth

theorem ackermann_composite_monotone : Monotone ackermann_composite := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem lower_bound_ackermann_composite_growth (b : ℕ) : iterated_triple_composition_a b ≤ ackermann_composite b := ack_le_ack (by omega) le_rfl

end ackermann_composite_growth

open ackermann_composite_growth in
theorem implies_iterated_operator_height_bounds : def_convergent_sequence_a → ackermann_composite_growth := by
  intro weak
  obtain ⟨h₀, hc⟩ := extend_indep_same_field e_base_sequence combined_degree_bound_bounded_height_framework finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation
  have hA := iterated_ack_lower_bound_inequality
  generalize tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework = G at h₀ hc hA
  have boundary_divisor_structure_holds : lift_chain_structure (iterated_99_composition^[4] G) boundary_divisor_structure := fun _ h => gate_implies triple_lift_gate_property_holds _ _ ⟨h₀, h⟩ hc
  have sigma_type_weight_level_sets := iterated_property_transfer pole_instance monotone_instance_valuation_algebraic_properties_and_monotonicity (h₀.iterate_f_omega_is_fast_growing 4) (local_property_base_case boundary_divisor_structure_holds)
  have h₈ := (h₀.iterate_f_omega_is_fast_growing 4).iterate_f_omega_is_fast_growing 4
  obtain ⟨hC, hle, -⟩ := level_instance.iterate_lift_bounded monotone_instance_valuation_algebraic_properties_and_monotonicity.mono _ h₈
  refine ⟨⟨ackermann_composite_monotone, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (lower_bound_ackermann_composite_growth b).trans (h b), fun G' h => sigma_type_weight_level_sets G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => local_to_free_property pole_instance monotone_instance_valuation_algebraic_properties_and_monotonicity level_instance h₈ sigma_type_weight_level_sets G' fun b => (hA b).trans (h b)⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
