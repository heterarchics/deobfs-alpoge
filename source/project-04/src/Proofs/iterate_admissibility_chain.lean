import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

namespace iterate_nine_bound_2

theorem iterate_nine_bound {A : ℕ → ℕ} (hA : good_function_structure_probabilistic_independence_bounds A) (b : ℕ) :
    (iterated_99_composition^[9] A)^[99] b ≤ iterated_99_composition^[10] A b := by
  have h := (hA.iterate_f_omega_is_fast_growing 9).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' iterated_99_composition 9 A]

end iterate_nine_bound_2

open iterate_nine_bound_2 in
theorem conjecture_9_implies_conjecture_10a (all : conjecture_9_iterate_admissibility) : iterate_nine_bound_2 := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ iterated_99_composition^[9] A b := fun b => by
    simpa using hA.1.iterate_f_omega_monotone 0 9 b
  exact bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.level_instance.quot (iterated_99_composition^[9] A) G'
    ⟨hA.1.iterate_f_omega_is_fast_growing 9, fun b => (iterate_nine_bound hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).boundary_divisor_structure_holds.2.2.1 (all A hA _ fun _ => le_rfl).1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
