module
public import Proofs.house_bound_height_spectrum

@[expose] public section

namespace valuation_height_bounds_4

def quadratic_sequence_property (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def square_characterization_via_sequences : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, quadratic_sequence_property M x u ∧ u 0 = y

def implies_square_characterization : Prop := quadratic_recurrence_characterization → square_characterization_via_sequences

def product_characterization_via_sequences : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, quadratic_sequence_property M (x + y) u ∧
    quadratic_sequence_property M x v ∧ quadratic_sequence_property M y w ∧ u 0 = v 0 + w 0 + 2 * z

def implies_product_characterization : Prop := quadratic_recurrence_characterization → product_characterization_via_sequences

def square_implies_product_characterization_valuation_height_bounds_5_3 : Prop := square_characterization_via_sequences → product_characterization_via_sequences

end valuation_height_bounds_4
