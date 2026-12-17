module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace entropy_decomposition_determinant

def abc_conjecture_epsilon_form : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end entropy_decomposition_determinant
