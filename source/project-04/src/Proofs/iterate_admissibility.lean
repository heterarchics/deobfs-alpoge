module
public import Proofs.iterate_admissibility_conjectures
import Proofs.height_iterated_derivative_approximation
import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem iterate_admissibility_prop_d : prop_d_polynomial_root_preservation_iterate_admissibility := by
  intro A hA G' hG'
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds A := hA.1
  have hlift : Lift A G' := ⟨cone_satisfaction, fun b => by
    have h := cone_satisfaction.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact transcendence_height_bounds.step_base_auxiliary_bound_instance A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
