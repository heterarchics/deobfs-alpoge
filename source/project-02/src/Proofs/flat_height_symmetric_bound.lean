import Proofs.height_bound_conjecture_7

namespace bounded_height_framework.Flat
open NumberField Module

def flat_height_bound (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  diophantine_approximation_height_bounds.ht x ≤ A * diophantine_approximation_height_bounds.normalized_varying_places_height x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def flat_symmetric_bound (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, flat_height_bound (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def flat_general_bound (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, flat_height_bound (1 + 1 / (t + 1)) (B t) (C t) (E t)

end bounded_height_framework.Flat
