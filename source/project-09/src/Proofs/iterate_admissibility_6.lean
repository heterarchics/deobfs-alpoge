import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem iterate_admissibility_degree_bound_holds : prop_e_minpoly_degree_bound_iterate_admissibility := by
  intro A hA G' hG'
  have f_is_additive : bounded_complexity_framework.entropy_admissibility A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.minpoly A G' ⟨hA.1, fun b => ?_⟩ f_is_additive
  have h := hA.1.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
