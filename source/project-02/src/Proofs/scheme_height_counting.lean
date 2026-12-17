import Proofs.scheme_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def flat_submodular_inequality {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens)
    (θ : Ω[𝒳.functionField⁄Base t]) (y : 𝒳) (m : ℕ) : Prop := m = 1 ∨ ∀ a : O,
  section_ring_hom t a ∈ Submodule.span (stalk_image_subring y) {c | ∃ f ∈ degree_submodule U, D (Base t) _ f = c • θ} →
    a ∈ IsLocalRing.maximalIdeal O ^ m

def scheme_height_bound_property (O : ValuationSubring F) (s : ℝ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ), bounded_formally_smooth_locus C O ν t i ∧ (∀ y, 0 < m y) ∧
    (∀ y, ∃ U θ, y ∈ U ∧ derivation_condition_on_open t U θ ∧ ∀ z ∈ U, flat_submodular_inequality t U θ z (m z)) ∧
    ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth) →
        ∑ p ∈ T, (1 / m (p (IsLocalRing.closedPoint k)) : ℝ) ≤ s

def genus_slope_function (g : ℕ) (s : ℝ) : ℝ := if 6 * s ≤ 2 * g - 2 then 3 * s else 2 * g - 2 - (2 * g - 2) ^ 2 / (12 * s)

def prop_height_bound_main : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : smooth_proper_integral_curve F) (C' : smooth_proper_integral_curve E)
  (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d →
  C.genus_2 = g → scheme_pullback_condition p → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, scheme_height_bound_property C (l.valuation F).valuationSubring s ∧ genus_slope_function g s ≤ r l) →
    mordell_weil_height_bound C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

def counting_bound_height_one_spectrum_scheme_height_bounds : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, scheme_height_bound_property C (l.valuation F).valuationSubring s ∧ genus_slope_function g s ≤ r l) →
    frame_degree C m - frame_degree C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end bounded_height_framework.scheme_height_bounds
