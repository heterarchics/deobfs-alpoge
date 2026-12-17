module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem sl2_no_eigenvector {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v boolean_component_weight
    have height_bound_bilinear : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← height_bound_bilinear, h], by rw [← height_bound_bilinear, h]⟩
    · have h' := hcon v boolean_component_weight h
      exact Or.inr ⟨by rw [← height_bound_bilinear, h', Pi.neg_apply], by rw [← height_bound_bilinear, h', Pi.neg_apply]⟩
  have drop_first_var_aeval := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have ceiling_quotient_formula := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have degree_formula_local_embedding_approximation := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at drop_first_var_aeval ceiling_quotient_formula degree_formula_local_embedding_approximation
  have hc : g.1 1 0 = 0 := by rcases drop_first_var_aeval with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases ceiling_quotient_formula with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at degree_formula_local_embedding_approximation
  rcases degree_formula_local_embedding_approximation with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end valuation_height_bounds_4
