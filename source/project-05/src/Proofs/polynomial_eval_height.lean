module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds

private theorem height_bound_polynomial_eval_algebraic_height_bounds_2 {F : Type} [Field F] [NumberField F] (b : ℝ) (x : F) :
    ∀ (m : ℕ) (P : F[X]), P.natDegree ≤ m → (∀ k, ht (P.coeff k) ≤ b) →
      ht (P.eval x) ≤ m * (ht x + Real.log 2) + (m + 1) * b := by
  intro m
  induction m with
  | zero =>
    intro P hP hb
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    simpa using hb 0
  | succ m ih =>
    intro P hP hb
    have hQ : P.divX.natDegree ≤ m := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have h₁ := ih P.divX hQ fun k => by simpa [coeff_divX] using hb (k + 1)
    have h₂ := height_add_le_log2_add_height_bound_algebraic_independence (P.divX.eval x * x) (P.coeff 0)
    have h₃ := height_mul_le_add_height_bound_algebraic_independence (P.divX.eval x) x
    rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linarith [hb 0]

theorem height_bound_polynomial_evaluation_algebraic_height_bounds_2_3 : height_bound_polynomial_evaluation_algebraic_height_bounds_2_2 := by
  intro F _ _ P n b x hP hb
  have hx := height_elem_nonneg x
  have hb₀ : 0 ≤ b := (height_elem_nonneg _).trans (hb 0)
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := height_bound_polynomial_eval_algebraic_height_bounds_2 b x n P hP hb
  nlinarith

end valuation_height_bounds_4.algebraic_height_bounds
