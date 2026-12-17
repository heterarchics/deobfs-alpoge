module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace valuation_height_bounds_4

open Height Module

def bounded_heights_property (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def height_count_bound_valuation_height_bounds_5 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def height_bound_realized_valuation_height_bounds_5_2 : Prop := bounded_heights_property height_count_bound_valuation_height_bounds_5

def height_bound_computable_valuation_height_bounds_5 : Prop := Computable₂ height_count_bound_valuation_height_bounds_5

end valuation_height_bounds_4
