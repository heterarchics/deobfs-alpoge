import Proofs.mordell_weil_height_scheme

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory Module NumberField IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F)

def height_one_set (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : smooth_proper_integral_curve E)
  (p : C'.X ⟶ C.X), scheme_pullback_condition p → mordell_weil_height_bound C' m (finrank F E * h)}

def frame_degree (m : ℕ) : ℝ := sInf (height_one_set C m)

def height_set_well_defined : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (m : ℕ), 2 ≤ C.genus_2 → 0 < m →
  (height_one_set C m).Nonempty ∧ BddBelow (height_one_set C m)

def height_difference_bound_scheme_height_bounds_2 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.genus_2 = g → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, exists_bounded_formally_smooth_model C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    frame_degree C m - frame_degree C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end bounded_height_framework.scheme_height_bounds
