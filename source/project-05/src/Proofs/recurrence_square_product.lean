module
public import Proofs.quadratic_sequence_characterization

@[expose] public section

namespace valuation_height_bounds_4

def second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def square_characterization_via_recurrence (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, quadratic_sequence_property M x u ∧ u 0 = y

def product_characterization_via_recurrence (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, quadratic_sequence_property M (x + y) u ∧
    quadratic_sequence_property M x v ∧ quadratic_sequence_property M y w ∧ u 0 = v 0 + w 0 + 2 * z

def recurrence_implies_square_characterization_valuation_height_bounds_5_2 : Prop :=
  ∀ M₁ : ℕ, second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 M₁ → square_characterization_via_recurrence (max M₁ 2)

def recurrence_implies_product_characterization : Prop :=
  ∀ M₁ : ℕ, second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 M₁ → product_characterization_via_recurrence (max M₁ 2)

def square_implies_product_characterization_valuation_height_bounds_5_2 : Prop :=
  ∀ M₀ : ℕ, square_characterization_via_recurrence M₀ → product_characterization_via_recurrence M₀

end valuation_height_bounds_4
