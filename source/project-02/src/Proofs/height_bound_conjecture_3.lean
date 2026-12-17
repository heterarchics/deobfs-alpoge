import Proofs.genus_asymptotic_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve IsLocalRing

def integral_closeness_condition {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ stalk_image_subring z ∧
    (z ∈ W ↔ regular_and_invertible z (s / c z ^ n))

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def height_one_bound_property (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), bounded_formally_smooth_locus C O ν t i ∧
    (∀ y, y ∈ U y ∧ derivation_condition_on_open t (U y) (c y • ω) ∧ flat_submodular_inequality t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, regular_and_invertible z (c y / c z)) ∧ integral_closeness_condition c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def height_bound_for_number_field [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  scheme_pullback_condition p → (∀ l ∈ S, height_one_bound_property C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def global_height_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → height_one_bound_property C O n → height_one_spectrum_bound_condition_scheme_height_bounds C O n

def parametric_height_bound : Prop := asymptotic_conjecture_framework fun g _ _ _ C N e => height_bound_for_number_field C ((4 * g + 2) * N + e)

def existence_high_genus_curve : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  height_one_bound_property C (l.valuation ℚ).valuationSubring 2

end bounded_height_framework.scheme_height_bounds
