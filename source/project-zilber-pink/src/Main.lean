import Proofs.abc_epsilon_form

open UniqueFactorizationMonoid

theorem abc_conjecture_radical_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  entropy_decomposition_determinant.abc_epsilon_form_unconditional
