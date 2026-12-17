module
public import Proofs.iterate_height_bound_convergence
import Proofs.schmidt_system_lift_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterate_reaches_property_instance_8 : iterate8_reaches_height_bounded_jacobian_perturbation := by
  intro G hG _ G' hG'
  refine lift_preserves_property_c_main G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ iterated_99_composition G b := hG.pow_99_iterate_bounded_by_f_omega (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.iterate_f_omega_monotone 1 7 b).trans (hG' b))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
