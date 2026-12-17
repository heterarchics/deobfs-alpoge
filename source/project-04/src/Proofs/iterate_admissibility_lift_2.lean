module
public import Proofs.iterate_admissibility_conjectures
public import Proofs.lift_height_bound_2

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

namespace iterate_lift_from_bound

theorem lift_iterate_dominated {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) (h : ∀ b, iterated_99_composition^[i + 1] G b ≤ G' b) :
    Lift (iterated_99_composition^[i] G) G' := by
  refine ⟨hG.iterate_f_omega_is_fast_growing i, fun b => ?_⟩
  have hl : (iterated_99_composition^[i] G)^[99] b ≤ iterated_99_composition (iterated_99_composition^[i] G) b := by
    simpa using (hG.iterate_f_omega_is_fast_growing i).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' iterated_99_composition i G] at hl
  exact hl.trans (h b)

end iterate_lift_from_bound

open iterate_lift_from_bound in
theorem iterate_admissibility_nine_implies_ten (all : conjecture_9_iterate_admissibility) : iterate_lift_from_bound := by
  intro A hA G' hG'
  have h_local_analytic_frac : modular_action_structure (iterated_99_composition^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.iterate_f_omega_monotone 0 9 b
  exact weighted_family.lift_implies_height_bound_conclusion _ _ (lift_iterate_dominated hA.1 9 hG') h_local_analytic_frac.1.1 h_local_analytic_frac.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
