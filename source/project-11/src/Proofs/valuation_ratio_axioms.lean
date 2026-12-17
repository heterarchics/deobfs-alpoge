import Proofs.height_one_valuation_isometry

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_ratio_properties

open NumberField

def integral_element_on_fixed_subfield : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ)
    (y : L), number_field_height_closure.prime_in_valuation_ideal w q → (∀ h, number_field_height_closure.isometry_condition_number_field_height_closure w h → h y = y) →
    ∃ n : ℤ, number_field_height_closure.valuation_ratio w q y = n

def valuation_bound_on_units_valuation_ratio_properties_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ) (v : ℤ) (y y' : L),
    number_field_height_closure.prime_in_valuation_ideal w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |number_field_height_closure.valuation_ratio w q y| ≤ padicValInt q v

def valuation_axioms_valuation_ratio_properties : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (q : ℕ),
    number_field_height_closure.prime_in_valuation_ideal w q →
    (∀ a : ℚ, a ≠ 0 → number_field_height_closure.valuation_ratio w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      number_field_height_closure.valuation_ratio w q (y * y') =
        number_field_height_closure.valuation_ratio w q y + number_field_height_closure.valuation_ratio w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ number_field_height_closure.valuation_ratio w q y) ∧
      (w.valuation L y = 1 ↔ number_field_height_closure.valuation_ratio w q y = 0)

def integer_approximation_existence_valuation_ratio_properties : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def smooth_number_factorization : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (real_inner_product_compatibility : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → real_inner_product_compatibility q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = bounded_height_framework.negation_vector v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * bounded_height_framework.negation_vector v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = real_inner_product_compatibility q

def prime_log_sum_bound_valuation_ratio_properties : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ bounded_height_framework.negation_vector v / A + bounded_height_framework.negation_vector E + δ ^ 2

end multivariate_polynomial_homogeneous.valuation_ratio_properties
