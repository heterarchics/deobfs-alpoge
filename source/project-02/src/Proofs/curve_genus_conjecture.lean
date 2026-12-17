import Proofs.height_bound_conjecture_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve IsLocalRing

def smoothness_condition_at_level_m {F : Type} [Field F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), bounded_formally_smooth_locus C O ν t i ∧ integral_closeness_condition c ∧
    ∀ y, y ∈ U y ∧ derivation_condition_on_open t (U y) (c y • ω) ∧ ∀ z ∈ U y, regular_and_invertible z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → flat_submodular_inequality t (U y) (c y • ω) z m)

def conjecture_genus_bound : Prop := asymptotic_conjecture_framework fun g _ _ _ C _ e => height_bound_for_number_field C ((2 * g + 1) / (g - 1) * (frame_degree C 2 - frame_degree C 1) + e)

def conjecture_genus_log_discriminant : Prop := asymptotic_conjecture_framework fun g F _ _ C _ e => height_bound_for_number_field C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : count_in_N C l ≠ 0), minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def existence_of_curves_with_smoothness : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → smooth_proper_integral_curve F), ∀ C : smooth_proper_integral_curve F, C.genus_2 = g →
    (∀ l, count_in_N C l ≠ 0 → smoothness_condition_at_level_m C (l.valuation F).valuationSubring m) → ∃ i, C.is_isomorphic (T i)

def counterexample_over_Q : Prop := ∀ m : ℕ, 0 < m → ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  count_in_N C l ≠ 0 ∧ smoothness_condition_at_level_m C (l.valuation ℚ).valuationSubring m ∧ height_one_bound_property C (l.valuation ℚ).valuationSubring m

end bounded_height_framework.scheme_height_bounds
