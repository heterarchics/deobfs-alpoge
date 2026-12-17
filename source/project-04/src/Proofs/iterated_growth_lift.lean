module
public import Proofs.iterate_height_bound_convergence
public import Proofs.fast_growing_iterate_bounds
public import Proofs.iterate_growth_homogeneous

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace lift_iterated_growth_bound

private theorem lift_iterated_growth {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hG' : ∀ b, (iterated_99_composition^[8] G) b ≤ G' b) :
    Lift (iterated_99_composition^[3] G) G' := by
  refine ⟨hG.iterate_f_omega_is_fast_growing 3, fun b => ?_⟩
  have h4 : iterated_99_composition^[4] G = iterated_99_composition (iterated_99_composition^[3] G) := Function.iterate_succ_apply' iterated_99_composition 3 G
  calc (iterated_99_composition^[3] G)^[99] b = (iterated_99_composition^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ iterated_99_composition (iterated_99_composition^[3] G) b := (hG.iterate_f_omega_is_fast_growing 3).pow_99_iterate_bounded_by_f_omega (by   norm_num) b
    _ = iterated_99_composition^[4] G b := by rw [h4]
    _ ≤ iterated_99_composition^[4 + 4] G b := hG.iterate_f_omega_monotone 4 4 b
    _ ≤ G' b := hG' b

end lift_iterated_growth_bound

theorem iterate_reaches_property_8_from_3 : ∀ (iterate3_conjunction : iterate3_reaches_all_properties_conjunction), lift_iterated_growth_bound := by
  intro size G hG hC G' hG'
  exact height_bound_implication_chain.implication_chain_step_nine_holds (iterated_99_composition^[3] G) G' (lift_iterated_growth_bound.lift_iterated_growth hG hG')
    (size G hG hC (iterated_99_composition^[3] G) fun _ => le_rfl)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
