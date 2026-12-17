module
public import Proofs.iterate_height_bound_convergence
public import Proofs.algebraic_independence_lift_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.lift_height_bound_3

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterate_reaches_eight : iterate_reaches_polynomial_root_height_bound_at_8 := by
  intro G hG _ H hH
  have hK : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[7] G) := hG.iterate_f_omega_is_fast_growing 7
  have hM : Lift (iterated_99_composition^[7] G) (iterated_99_composition^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main.instance_lift_preserves_height_bound_2 _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.pow_99_iterate_bounded_by_f_omega (i := 2) (by norm_num) b).trans ?_
  have z_sub_x_ne_zero : iterated_99_composition^[8] G b = iterated_99_composition (iterated_99_composition^[7] G) b := by rw [Function.iterate_succ_apply']
  exact z_sub_x_ne_zero ▸ hH b

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
