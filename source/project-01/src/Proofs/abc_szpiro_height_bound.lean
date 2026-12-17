module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds Real

def weierstrass_curve_ab_valuation_height_bounds_5_2 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def coprime_sum_curve_existence : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ minimal_discriminant W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (weierstrass_curve_ab_valuation_height_bounds_5_2 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ curve_radical_bound W ≤ 4 * radical_diophantine_approximation_height_bounds (a * b * c)

def log_height_bound_conjecture_valuation_height_bounds_5 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ minimal_discriminant W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (weierstrass_curve_ab_valuation_height_bounds_5_2 a b).baseChange ℚ) ∧
      curve_radical_bound W ≤ 4 * radical_diophantine_approximation_height_bounds (a * b * c) ∧
      log c ≤ (2 + η) * integral_height_integer_curve W + C

def conj_implies_log_bound : Prop := coprime_sum_curve_existence → archimedean_height_power_inequality → height_bound_via_j_invariant_valuation_height_bounds_5_3 → log_height_bound_conjecture_valuation_height_bounds_5

def log_height_bound_implies_szpiro_and_abc : Prop := log_height_bound_conjecture_valuation_height_bounds_5 → szpiro_conjecture_valuation_height_bounds_5 → full_assumptions_bundle_extended

end valuation_height_bounds_3
