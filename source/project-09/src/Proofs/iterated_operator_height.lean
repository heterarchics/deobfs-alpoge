module
public import Proofs.iterate_height_bound_convergence
public import Proofs.iterate_growth_homogeneous
public import Proofs.number_field_height_bound_2

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem size_implies_iterated_operator_height_bounds (size : iterate3_reaches_all_properties_conjunction) : iterate_reaches_height_lower_bound_at_8 := by
  intro G hG hC G' hG'
  have h3 : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[3] G) := hG.iterate_f_omega_is_fast_growing 3
  have h4 : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[4] G) := hG.iterate_f_omega_is_fast_growing 4
  have house_zero_eq_zero_house_function_and_theta_polynomials : height_bound_implication_chain.coefficient_norm_nullstellensatz (iterated_99_composition^[4] G) := by
    refine height_bound_implication_chain.implication_chain_step_nine_holds _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' iterated_99_composition] at this
    exact this
  refine height_bound_implication_chain.implication_chain_step_10_height_bound_implication_chain_3 _ _ ⟨h4, fun b => ?_⟩ house_zero_eq_zero_house_function_and_theta_polynomials
  have := h4.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' iterated_99_composition] at this
  exact this.trans ((hG.iterate_f_omega_monotone 5 3 b).trans (hG' b))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
