module
public import Proofs.iterate_height_bound_convergence
public import Proofs.fast_growing_iterate_bounds
public import Proofs.algebraic_independence_lift_bounds
public import Proofs.poly_coeff_sum_bounds_2

public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace lift_iterate_seven_bound

theorem lift_iterate_composition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : Lift G (iterated_99_composition^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.iterate_f_omega_monotone 1 6 b)

theorem iterate_ninety_nine_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) :
    (iterated_99_composition^[7] G)^[99] b ≤ iterated_99_composition^[8] G b := by
  have h := (hG.iterate_f_omega_is_fast_growing 7).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' iterated_99_composition 7 G]

end lift_iterate_seven_bound

open lift_iterate_seven_bound in
theorem iterate_reaches_property_step_seven_to_eight (all : iterate7_reaches_all_height_bounds_conjunction) : lift_iterate_seven_bound := by
  intro G hG hc G' hG'
  exact height_bound_implication_chain.implication_chain_step_two_lift (iterated_99_composition^[7] G) G'
    ⟨hG.iterate_f_omega_is_fast_growing 7, fun b => (iterate_ninety_nine_iterate_bound hG b).trans (hG' b)⟩
    (lift_preserves_height_bound_algebraic_independence_bounding_3 G _ (lift_iterate_composition hG)) (all G hG hc _ fun _ => le_rfl).1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
