import Proofs.scheme_height_counting
import Proofs.valuation_discriminant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module NumberField IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : HeightOneSpectrum (𝓞 F))

def minimal_height_bound : ℝ :=
  sInf (insert (2 * C.genus_2 - 2 : ℝ) (genus_slope_function C.genus_2 '' {s | scheme_height_bound_property C (l.valuation F).valuationSubring s}))

def minimal_height_bound_properties : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.genus_2 → 0 ≤ minimal_height_bound C l ∧ minimal_height_bound C l ≤ threshold_power C l ∧
    ∀ s, scheme_height_bound_property C (l.valuation F).valuationSubring s → minimal_height_bound C l ≤ genus_slope_function C.genus_2 s

def height_bound_with_error_scheme_height_bounds : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F), finrank ℚ F ≤ d → C.genus_2 = g → frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end bounded_height_framework.scheme_height_bounds
