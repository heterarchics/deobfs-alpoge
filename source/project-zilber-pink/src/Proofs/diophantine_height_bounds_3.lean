module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace diophantine_approximation_height_bounds

open NumberField Real Module

def height_bound_property_diophantine_approximation_height_bounds (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (normalized_varying_places_height x + log |(discr F : ℝ)| / d) + C

def uniform_height_bound_exists_diophantine_approximation_height_bounds : Prop := ∀ ε > 0, ∀ d, ∃ C, height_bound_property_diophantine_approximation_height_bounds d ε C

def exists_computable_bound_diophantine_approximation_height_bounds : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (C d n)

end diophantine_approximation_height_bounds
