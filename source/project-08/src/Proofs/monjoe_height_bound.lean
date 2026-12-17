module
public import Proofs.prime_height_bound_curve
public import Proofs.j_invariant_integer_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

noncomputable def monjoe_power_series_expression {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def monjoe_coefficient_bound (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def monjoe_coefficient_recurrence_valuation_height_bounds_5_3 : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (monjoe_power_series_expression (j₀ : R) φ) =
        (monjoe_coefficient_bound j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (monjoe_power_series_expression (j₀ : R) (trunc N φ : R⟦X⟧))

def polynomial_height_valuation_height_bounds_5 (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def h_height_condition (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (polynomial_height_valuation_height_bounds_5 Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def height_condition_axioms : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → h_height_condition H e P → h_height_condition H e' P) ∧
    (∀ e : ℤ, h_height_condition H e 0) ∧
    h_height_condition H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → h_height_condition H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), h_height_condition H e P → h_height_condition H f Q →
      h_height_condition H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), h_height_condition H e P → h_height_condition H e Q →
      h_height_condition H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), h_height_condition H e P → h_height_condition H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → h_height_condition H e P →
      h_height_condition H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      h_height_condition H e (Polynomial.C (L : ℚ) * P) → h_height_condition H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), h_height_condition H e (Polynomial.X ^ 3 * P) → h_height_condition H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, h_height_condition H (w i) (coeff i A)) → (∀ j ≤ M, h_height_condition H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, h_height_condition H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), h_height_condition H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def monjoe_height_bound_statement : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → h_height_condition H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      h_height_condition H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (monjoe_power_series_expression (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def height_implies_monjoe_bound : Prop := height_condition_axioms → monjoe_height_bound_statement

def monjoe_pipeline : Prop :=
  monjoe_coefficient_recurrence_valuation_height_bounds_5_3 → height_condition_axioms → monjoe_height_bound_statement → j_invariant_integer_coefficient_bound_valuation_height_bounds_5_3

end valuation_height_bounds_4
