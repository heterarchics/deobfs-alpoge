import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 weighted_family

theorem conjecture_4b_result : conjecture_4b_iterate_admissibility_iterated_bound := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.pole_instance
  have s := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity
  have t := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.level_instance
  have h₃ := hA.iterate_pair_distinct 3
  have pole : padic_matrix_existence (iterated_99_composition^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.nonempty_extension_existence_valuation_ideal_multiplicative_properties s.level _ _ _ _ (circle_integral_of_form hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (final_transfer_result t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, eval_sum_poly⟩ := (local_property_base_case (local_property_iterate hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, iterated_99_composition (iterated_99_composition^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' iterated_99_composition 3 A]
    exact hG' b
  exact t.sub_fin_succ s.mono _ _ (h₃.lift_from_iterate_dominates (0 + 1) fun b => (h₃.pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans (top b)) la va cf
    le pole eval_sum_poly

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
