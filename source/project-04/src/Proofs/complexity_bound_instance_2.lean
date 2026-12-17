import Proofs.valuation_covering_conditions
import Proofs.bounded_denominators_height

set_option autoImplicit false
namespace transcendence_main_conjectures.height_bounded_denominators.W

theorem main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2 := by
  unfold transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2 derivation_approximation_framework.uniform_bound_alg_closed
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨bounded_denominators_range_subset z x, fun h => ⟨bounded_denominators_monotone h, bounded_denominators_component h, fun μ _ w hw => bounded_denominators_transitive h hw⟩, bounded_denominators_product, fun a b ha hb => bounded_denominators_ring_ops ha hb⟩

end transcendence_main_conjectures.height_bounded_denominators.W
