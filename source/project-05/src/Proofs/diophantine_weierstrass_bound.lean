module
public import Proofs.weierstrass_height_bounds_2
public import Proofs.abc_szpiro_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

def bounding_function_three_power (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def effective_bound_for_all_growth_functions : Prop :=
  ∀ C : ℕ → ℕ, weierstrass_log_height_bound_valuation_height_bounds_5 C → ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (bounding_function_three_power C n)

def computability_of_bound_function : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (bounding_function_three_power C)

def weierstrass_curve_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    complex_archimedean_height_factor W ≤ 1152 * π * curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) * (1 + log (curve_invariant_max_norm W / ‖W.Δ‖))

def diophantine_weierstrass_curve_existence : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ minimal_discriminant W ∧
      curve_radical_bound W ≤ 4 * radical_diophantine_approximation_height_bounds (a * b * c) ∧
      log c ≤ (2 + η) * integral_height_integer_curve W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def main_implication_chain_valuation_height_bounds_5_2 : Prop := coprime_sum_curve_existence → archimedean_height_power_inequality → weierstrass_curve_height_bound_valuation_height_bounds_5_3 → diophantine_weierstrass_curve_existence

def diophantine_implies_effective_bound_valuation_height_bounds_5_3 : Prop := diophantine_weierstrass_curve_existence → effective_bound_for_all_growth_functions

end valuation_height_bounds_4
