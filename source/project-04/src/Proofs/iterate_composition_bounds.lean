import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.weighted_family bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity

namespace iterate_composition_bounds

theorem iterate_composition_bound_iterate_composition_bounds {A G' : ℕ → ℕ} (hG' : ∀ b, iterated_99_composition^[8] A b ≤ G' b) (b : ℕ) :
    iterated_99_composition^[4] (iterated_99_composition^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem iterate_preserves_local_property {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (loc : lift_chain_structure G modular_action_structure) (is_scalar_tower_map : hydra_growth_complexity_bounds G) :
    lift_chain_structure (iterated_99_composition^[4] G) valuation_conductor_and_jacobian := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, cartan_element_bracket_action, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (iterated_99_composition^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.iterate_f_omega_is_fast_growing 3).pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' iterated_99_composition 3 G]
      exact hG' b)
  exact level_instance.mono_degree_tower_prop monotone_instance_valuation_algebraic_properties_and_monotonicity.mono level_instance.base level_instance.minpoly pole_instance.tangent _ _ _ _
    (circle_integral_of_form h 0 top) la ta cartan_element_bracket_action is_scalar_tower_map (final_transfer_result level_instance h loc)

end iterate_composition_bounds

theorem iterate_admissibility_four_implies_eight (is_scalar_tower_map : conjecture_4b_iterate_admissibility_iterated_bound) : iterate_composition_bounds := fun A base G' hG' => by
  have hA : good_function_structure_probabilistic_independence_bounds A := base.1
  have loc : lift_chain_structure (iterated_99_composition^[4] A) modular_action_structure := local_property_iterate hA base.2.2.1 4
  exact iterate_composition_bounds.iterate_preserves_local_property (hA.iterate_f_omega_is_fast_growing 4) loc (is_scalar_tower_map A base _ fun _ => le_rfl) G'
    (iterate_composition_bounds.iterate_composition_bound_iterate_composition_bounds hG')

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
