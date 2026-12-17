import Proofs.diophantine_pair_determinant

section

namespace bounded_height_framework.V.main_estimates_and_descent

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

def root_height_bound_height_bounds_valuations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def height_sum_bound_height_bounds_valuations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end bounded_height_framework.V.main_estimates_and_descent
