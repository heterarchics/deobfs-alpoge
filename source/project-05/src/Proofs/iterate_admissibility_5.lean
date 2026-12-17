import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterate_admissibility_prop_c : prop_c_finiteness_special_set_iterate_admissibility := by
  intro A hA G' hG'
  exact bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.main_result_height_bound_roth_theorem_6 A G'
    ⟨hA.1, fun b => (hA.1.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b).trans (hG' b)⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
