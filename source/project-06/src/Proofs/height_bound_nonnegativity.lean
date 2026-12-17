import Proofs.root_height_descent
import Proofs.minkowski_discriminant_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial bounded_height_framework.D

variable {F : Type} [Field F] [NumberField F]

theorem field_lower_bound : 1 ≤ height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := house_degree_nonneg F
  unfold height_bound_constant_def
  nlinarith

theorem nonneg_algebraic_number_theory_minkowski_7 (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : 0 ≤ problem_complexity_measure G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ diophantine_approximation_height_bounds.ht x := fun x => by
    unfold diophantine_approximation_height_bounds.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : analytic_growth_bounds F, 0 ≤ height_of_mv_polynomial P := fun P => by
    unfold height_of_mv_polynomial
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ polynomial_in_X_height G := by
    unfold polynomial_in_X_height
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold problem_complexity_measure
  linarith [h₀ α, h₀ β, h₁ lam]

end bounded_height_framework.algebraic_number_theory_minkowski
