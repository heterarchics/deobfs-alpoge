import Proofs.minimal_height_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve IsLocalRing

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def height_one_spectrum_bound_condition_scheme_height_bounds (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), bounded_formally_smooth_locus C O ν t i ∧
    (∀ y, y ∈ U y ∧ derivation_condition_on_open t (U y) (c y • ω) ∧ flat_submodular_inequality t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ degree_submodule (U y)) ∧ (∀ i j, stalk_eval_at_point (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def height_sum_bound_scheme_height_bounds [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  scheme_pullback_condition p → (∀ l ∈ S, height_one_spectrum_bound_condition_scheme_height_bounds C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def asymptotic_conjecture_framework (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], smooth_proper_integral_curve F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def genus_bound_with_ratios : Prop := asymptotic_conjecture_framework fun g _ _ _ C _ e =>
  height_sum_bound_scheme_height_bounds C ((2 * g + 1) / (g - 1) * (frame_degree C 2 - frame_degree C 1) + e)

def genus_bound_linear : Prop := asymptotic_conjecture_framework fun g _ _ _ C _ e => 4 * (g - 1) * frame_degree C 1 ≤ g * (frame_degree C 2 - frame_degree C 1) + e

def genus_bound_scaled_by_N : Prop := asymptotic_conjecture_framework fun g _ _ _ C N e => height_sum_bound_scheme_height_bounds C ((4 * g + 2) * N + e)

def genus_bound_discriminant_plus_prime_sum : Prop := asymptotic_conjecture_framework fun g F _ _ C _ e => height_sum_bound_scheme_height_bounds C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : count_in_N C l ≠ 0), minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def genus_bound_half_N : Prop := asymptotic_conjecture_framework fun g _ _ _ C N e => frame_degree C 1 ≤ g / 2 * N + e

def genus_bound_discriminant_half : Prop := asymptotic_conjecture_framework fun g F _ _ C _ e => frame_degree C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : count_in_N C l ≠ 0), minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) + e

def curve_existence_from_height_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → smooth_proper_integral_curve F), ∀ C : smooth_proper_integral_curve F, C.genus_2 = g → (∀ l, count_in_N C l ≠ 0 → ∃ k : ℕ,
    height_one_spectrum_bound_condition_scheme_height_bounds C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * minimal_height_bound C l + η ≤ (g - 1) * k) →
      ∃ i, C.is_isomorphic (T i)

def curve_existence_rational_height_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → smooth_proper_integral_curve F), ∀ C : smooth_proper_integral_curve F, C.genus_2 = g → (∀ l, count_in_N C l ≠ 0 → ∃ ν : ℕ,
    scheme_height_bound_property C (l.valuation F).valuationSubring (ν / m) ∧
      height_one_spectrum_bound_condition_scheme_height_bounds C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.is_isomorphic (T i)

def existence_genus3_height2_over_Q_scheme_height_bounds_2 : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  height_one_spectrum_bound_condition_scheme_height_bounds C (l.valuation ℚ).valuationSubring 2

def arbitrary_precision_height_over_Q_scheme_height_bounds_2 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  count_in_N C l ≠ 0 ∧ scheme_height_bound_property C (l.valuation ℚ).valuationSubring (1 / m) ∧
    height_one_spectrum_bound_condition_scheme_height_bounds C (l.valuation ℚ).valuationSubring m

end bounded_height_framework.scheme_height_bounds
