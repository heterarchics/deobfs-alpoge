module
public import Proofs.rational_approx_witt_vector

@[expose] public section

namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

theorem rational_function_approximation_existence_witt_vector_filtration_and_weighted_graded_3 : polynomial_substitution_evaluation := by
  intro p _ K _ _ n α β _ _ den num c hden hnum
  refine ⟨fun l => rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l), fun l => ?_, fun l => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inl : α → α ⊕ β) den).trans hden
      have h2 : (X (Sum.inr l) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ 1 :=
        (totalDegree_X _).le
      omega
    · exact (totalDegree_rename_le (Sum.inl : α → α ⊕ β) (num l)).trans ((hnum l).trans (Nat.le_succ c))
  · simp only [rel, witt_eval_hom_witt_vector_polynomial_idioms, map_sub, map_mul, coe_eval₂Hom, eval₂_rename, eval₂_X]
    rfl

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
