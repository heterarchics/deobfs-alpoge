module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

def j_invariant_power_series_existence : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ p : ℕ → Polynomial ℚ, (∀ n, (p n).natDegree ≤ n) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (modular_equation_condition (j₀ : K) u φ ↔ ∀ n, coeff n φ = Polynomial.aeval u (p n))

def j_invariant_integer_coefficient_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ → Polynomial ℚ), j₀ = 0 ∨ j₀ = 1728 → (∀ n, (p n).natDegree ≤ n) →
    (∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      modular_equation_condition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) →
    ∀ n, ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
        (((6 * (3 * n + 1).factorial : ℕ) : ℚ) ^ (100 * n)) • p n ∧
      ∀ i, (Q.coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)

def j_invariant_main_consequence_valuation_height_bounds_5_3 : Prop := j_invariant_power_series_existence → j_invariant_integer_coefficient_bound_valuation_height_bounds_5_3 → integer_polynomial_approximation_valuation_height_bounds_5

end valuation_height_bounds_4
