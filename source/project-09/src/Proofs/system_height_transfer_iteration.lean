module
public import Proofs.iterate_height_bound_convergence
public import Proofs.injective_rename_bounds
public import Proofs.fast_growing_iterate_bounds

public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterate_reaches_system_height_transfer : iterate_reaches_system_height_transfer_at_8 := by
  intro G hG _ G' hG'
  refine height_bound_implication_chain.implication_chain_step_4_holds (iterated_99_composition^[7] G) G' ⟨hG.iterate_f_omega_is_fast_growing 7, fun b => ?_⟩
  have h := (hG.iterate_f_omega_is_fast_growing 7).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' iterated_99_composition 7 G] at h
  exact h.trans (hG' b)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
