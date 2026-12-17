module
public import Proofs.naive_height_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField Real Module diophantine_approximation_height_bounds

def height_bound_with_discriminant_term : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (naive_height_function a b c x + log |(discr F : ℝ)| / d) + C

def height_bound_with_multiplicative_constant : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * naive_height_function a b c x + A * (1 + log |(discr F : ℝ)|)

def elliptic_curve_j_height_bound : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (conductor_height_height_valuation_decomposition W + log |(discr F : ℝ)| / d) + C

def elliptic_curve_j_height_bound_multiplicative : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * conductor_height_height_valuation_decomposition W + A * (1 + log |(discr F : ℝ)|)

def elliptic_curve_conductor_height_bound : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minimal_discriminant_valuation v W).Finite ∧
        discriminant_height W ≤ (6 + ε) * (minimal_discriminant_height W + log |(discr F : ℝ)| / d) + C

def elliptic_curve_conductor_height_bound_multiplicative : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => minimal_discriminant_valuation v W).Finite ∧
        discriminant_height W ≤ (6 + ε) * minimal_discriminant_height W + A * (1 + log |(discr F : ℝ)|)

end bounded_height_framework.height_valuation_decomposition
