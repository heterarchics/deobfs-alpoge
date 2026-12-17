module
public import Proofs.lagrange_interpolation_setup

@[expose] public section

open scoped BigOperators
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

theorem valuation_decomposition_finite_set : lagrange_interpolation_eval := by
  intro R ι _ _ _ θ a i
  rw [eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro σ _ hσ
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ _⟩)
      (by simp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end bounded_height_framework.height_bound_implications.Loc
