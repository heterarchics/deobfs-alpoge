import Proofs.root_height_descent
import Proofs.factorial_log_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

section
variable {F : Type} [Field F] [NumberField F]

private theorem height_nonneg_height_bound_main_3 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem nonneg_algebraic_number_theory_minkowski_7 (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : 0 ≤ problem_complexity_measure G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ height_of_mv_polynomial P := fun P =>
    Finset.sum_nonneg fun _ _ => height_nonneg_height_bound_main_3 _
  have h_min_spec : 0 ≤ polynomial_in_X_height G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold problem_complexity_measure
  linarith [height_nonneg_height_bound_main_3 α, height_nonneg_height_bound_main_3 β, hP0 lam]

end

theorem factorial_bound_condition_holds : factorial_bound_condition := by
  intro B hT hB a N d F _ _ _ G α β lam matrix_step_data s t hs
  have h1 := hB a N F G α β lam matrix_step_data s t hs
  have h2 := hT (B a N) F
  have h0 := nonneg_algebraic_number_theory_minkowski_7 G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold problem_complexity_measure at h1 h3
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski
