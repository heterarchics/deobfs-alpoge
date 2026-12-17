module
public import Proofs.torsion_valuation_height
public import Proofs.elliptic_division_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Matrix PowerSeries WeierstrassCurve
open scoped Classical

def weierstrass_curve_j0_t {K : Type} [CommRing K] (j₀ : ℤ) (t : K) : WeierstrassCurve K :=
  if j₀ = 1728 then { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t }
  else { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 }

def j0_scaled_x {K : Type} [Field K] (j₀ : ℤ) (θ : K) (x : K) : K :=
  if j₀ = 1728 then -x else θ * x

def reduction_condition_p_j0 (p : ℕ) (j₀ a b l : ℤ) {K : Type} [Field K] (θ : K) : Prop :=
  (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + 1 ∨
    j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ (p : ℤ) ∣ l ^ 2 + l + 1) ∧
    (p : ℤ) ∣ a + b * l

def existence_of_good_reduction_valuation_height_bounds_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (j₀ : ℤ) (p : ℕ), W.Δ ≠ 0 → p.Prime → j₀ = 0 ∨ j₀ = 1728 → (j₀ = 1728 → W.c₄ ≠ 0) →
    (j₀ = 0 → W.c₆ ≠ 0) →
    w.valuation L 6 = 1 → w.valuation L (j_invariant_variant W) ≤ 1 → w.valuation L (j_invariant_variant W - j₀) < 1 →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
        (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L')
        (s : Finset (weierstrass_curve_j0_t j₀ (0 : L')).toAffine.Point),
        0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
        w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = weierstrass_curve_j0_t j₀ t₀ ∧
        s.card = p ^ 2 ∧ ∀ P ∈ s, p • P = 0

def invariant_under_variable_change_valuation_height_bounds_5_2 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K)
    (ε : (C • W).toAffine.Point ≃+ W.toAffine.Point) (p : ℕ) (T : (C • W).toAffine.Point),
    W.Δ ≠ 0 → (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) → p.Prime →
      addOrderOf T = p → modified_c4_invariant (C • W) p T = modified_c4_invariant W p (ε T)

def main_congruence_condition_valuation_height_bounds_5 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 →
    p.Prime → 5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → specialization_data_valuation_height_bounds_5 W p T w →
      ∃ (j₀ a b : ℤ) (l : ℕ) (θ : L), reduction_condition_p_j0 p j₀ a b l θ ∧
        w.valuation L (j_invariant_variant (W.baseChange L) - j₀) < 1 ∧
        ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
          (e : ℕ) (t₀ : L') (C : VariableChange L')
          (ε : (C • (W.baseChange L).baseChange L').toAffine.Point ≃+
            ((W.baseChange L).baseChange L').toAffine.Point)
          (T' : (C • (W.baseChange L).baseChange L').toAffine.Point), 0 < e →
          (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
          w'.valuation L' t₀ < 1 → C • (W.baseChange L).baseChange L' = weierstrass_curve_j0_t j₀ t₀ →
          (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
          (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
            w'.valuation L' ((l • T').xRep 0 -
              j0_scaled_x j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1

def division_polynomial_vanishing : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ), W.Δ ≠ 0 →
    Odd n → (n : K) ≠ 0 → P ≠ 0 → (n • P = 0 ↔ (W.preΨ n).eval (P.xRep 0) = 0)

def valuation_separation_of_torsion : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (p : ℕ)
    (s : Finset (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p →
    w.valuation L (6 * p : L) = 1 → s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) →
    ∀ P Q : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 →
      w.valuation L (P.xRep 0) ≤ 1 ∧
      w.valuation L (((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).derivative.eval (P.xRep 0)) = 1 ∧
      (Q ≠ 0 → Q ≠ P → Q ≠ -P → w.valuation L (P.xRep 0 - Q.xRep 0) = 1)

def hypothesis_bundle_1 : Prop :=
  torsion_point_valuation_bound_valuation_height_bounds_5 → torsion_point_injectivity → division_polynomial_vanishing → valuation_separation_of_torsion

def approximation_by_zero_torsion : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (p : ℕ)
    (s : Finset (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point) (P : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 →
    s.card = p ^ 2 → (∀ Q ∈ s, p • Q = 0) → addOrderOf P = p →
      ∃ P₀ : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧ ∀ k : ℕ, 0 < k → k < p →
        w.valuation L ((k • P).xRep 0 - (k • P₀).xRep 0) < 1

def laurent_series_lift_of_torsion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P₀ = p →
      ∃ (T : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
        (x : ℕ → K⟦X⟧), addOrderOf T = p ∧ ∀ k, 0 < k → k < p →
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) ∧
          constantCoeff (x k) = (k • P₀).xRep 0 ∧
          ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
            (∀ i, 0 < i → i < p → w.valuation K ((i • P₀).xRep 0) ≤ 1) →
              ∀ n, w.valuation K (coeff n (x k)) ≤ 1

def j_invariant_expansion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point)
    (x₁ x_power_series : K⟦X⟧), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) →
      ∃ (u : K) (φ : K⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : K) u φ ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
        modified_c4_invariant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T - j₀ -
            Polynomial.aeval (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀)
              (trunc μ φ) =
          (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀) ^ μ *
            HahnSeries.ofPowerSeries ℤ K g

def integral_coefficients_of_phi : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (j₀ : ℤ) (u : L)
    (φ : L⟦X⟧), p.Prime → 5 ≤ p → w.valuation L (6 * p : L) = 1 → cm_point_condition p j₀ u →
      modular_equation_condition (j₀ : L) u φ → ∀ n, w.valuation L (coeff n φ) ≤ 1

def p_torsion_implies_good_reduction : Prop := p_torsion_product_number_field_valuation_height_bounds_5_3 → existence_of_good_reduction_valuation_height_bounds_5

def derivative_nonvanishing_and_valuation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ) (P : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf P = p →
      ((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 ∧
      ∀ (_ : NumberField K) (w : HeightOneSpectrum (𝓞 K)), w.valuation K (6 * p : K) = 1 →
        (∀ i, 0 < i → i < p → w.valuation K ((i • P).xRep 0) ≤ 1) →
          w.valuation K (((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1

def hypothesis_bundle_3 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → division_polynomial_vanishing → valuation_separation_of_torsion → derivative_nonvanishing_and_valuation

def division_polynomial_to_laurent_lift : Prop := division_polynomial_vanishing → derivative_nonvanishing_and_valuation → laurent_series_lift_of_torsion

def division_polynomial_to_approximation : Prop := division_polynomial_vanishing → valuation_separation_of_torsion → approximation_by_zero_torsion

def valuation_bound_to_main_congruence : Prop := torsion_point_valuation_bound_valuation_height_bounds_5 → torsion_point_injectivity → main_congruence_condition_valuation_height_bounds_5

def division_polynomial_formula_to_vanishing : Prop := division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3 → division_polynomial_vanishing

def long_implication_chain_for_p_adic_approximation : Prop :=
  variable_change_x_scaling → integer_polynomial_approximation_valuation_height_bounds_5 → existence_of_good_reduction_valuation_height_bounds_5 → invariant_under_variable_change_valuation_height_bounds_5_2 → main_congruence_condition_valuation_height_bounds_5 → division_polynomial_vanishing →
    valuation_separation_of_torsion → approximation_by_zero_torsion → laurent_series_lift_of_torsion → j_invariant_expansion → integral_coefficients_of_phi →
      p_adic_approximation_statement_valuation_height_bounds_5

end valuation_height_bounds_4
