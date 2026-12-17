import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity

theorem conjecture_4a_holds : conjecture_4a_iterate_admissibility_padic_matrix := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (iterated_99_composition^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.iterate_pair_distinct 3).pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact level_instance.pole monotone_instance_valuation_algebraic_properties_and_monotonicity.mono pole_instance.ext pole_instance.nonempty_extension_existence_valuation_ideal_multiplicative_properties monotone_instance_valuation_algebraic_properties_and_monotonicity.level _ _ _ _ (circle_integral_of_form h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (final_transfer_result level_instance h loc)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
