module
public import Proofs.weighted_poly_approximation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

def cubic_polynomial_from_coefficients (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def mahler_measure_approximation_bound (β schwarz_form_and_metric_smoothness : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binary_cubic_form c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (cubic_polynomial_from_coefficients c).mahlerMeasure * max 1 schwarz_form_and_metric_smoothness ≤ y →
      ((cubic_polynomial_from_coefficients c).mahlerMeasure * y) ^ (-beta_shift β) / 150 < |α - x / y|

def exists_bound_for_beta : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ schwarz_form_and_metric_smoothness : ℝ, mahler_measure_approximation_bound β schwarz_form_and_metric_smoothness

def sequence_of_bounds (schwarz_form_and_metric_smoothness : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → mahler_measure_approximation_bound (1 / ((n : ℝ) + 1)) (schwarz_form_and_metric_smoothness n)

end bounded_height_framework.diophantine_approximation_bounds_2
