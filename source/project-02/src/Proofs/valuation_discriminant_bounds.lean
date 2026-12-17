import Proofs.scheme_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module NumberField IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : HeightOneSpectrum (𝓞 F))

def count_in_N : ℕ∞ := ⨅ (ν : ℕ) (_ : exists_bounded_formally_smooth_model C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def threshold_power : ℕ := (min ((2 * C.genus_2 - 2 : ℕ) : ℕ∞) (3 * count_in_N C l)).toNat

def finiteness_and_characterization_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), {l | count_in_N C l ≠ 0}.Finite ∧
  ∀ l, count_in_N C l = 0 ↔ C.has_smooth_proper_model (l.valuation F).valuationSubring

def global_zeta_properties : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F), finrank ℚ F ≤ d → C.genus_2 = g → frame_degree C 2 - frame_degree C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, threshold_power C l * Real.log (Ideal.absNorm l.asIdeal) + A

end bounded_height_framework.scheme_height_bounds
