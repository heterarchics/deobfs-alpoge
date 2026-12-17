import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem conjecture_2_main_theorem : conjecture_2_iterated_germ_extension := by
  intro A hA G hG h_bounded_2 G' hG'
  have loc : modular_action_structure G := hA.2.2.1 G hG
  have level := valuation_algebraic_properties_and_monotonicity.level_instance.level G (iterated_99_composition G) ⟨h_bounded_2, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact valuation_algebraic_properties_and_monotonicity.level_instance.adjoin G (iterated_99_composition G) G' ⟨h_bounded_2.iterated_99_composition, hG'⟩ level

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
