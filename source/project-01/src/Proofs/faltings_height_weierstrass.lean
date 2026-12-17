module
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module MeasureTheory

def weierstrass_cubic_polynomial {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def complex_archimedean_height_factor (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖weierstrass_cubic_polynomial W x‖⁻¹

noncomputable def real_archimedean_height_factor (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x : ℝ | 0 < weierstrass_cubic_polynomial W x}, (√(weierstrass_cubic_polynomial W x))⁻¹

def period_pair_matches_invariants (W : WeierstrassCurve ℂ) (L : PeriodPair) : Prop :=
  L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def period_lattice_covolume (L : PeriodPair) : ℝ := |(L.ω₁ * (starRingEnd ℂ) L.ω₂).im|

noncomputable def curve_invariant_max_norm (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

noncomputable def integral_height_integer_curve (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (complex_archimedean_height_factor (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def faltings_height_valuation_height_bounds_5_2 (W : WeierstrassCurve F) : ℝ :=
  (naive_height W - (∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6)) / finrank ℚ F) / 12

noncomputable def faltings_height_valuation_height_bounds_5_3 (W : WeierstrassCurve F) : ℝ :=
  naive_height W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖)) / finrank ℚ F

end NumberField

def szpiro_conjecture_valuation_height_bounds_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    integral_height_integer_curve W ≤ (1 / 2 + δ) * log (curve_radical_bound W) + C

def szpiro_discriminant_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    c * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ)) ≤ real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) ∧
    ∀ L : PeriodPair, period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
      c * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ)) ≤ ‖ω‖

def divisor_function_bound_valuation_height_bounds_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C * (curve_radical_bound W : ℝ) ^ δ

def faltings_height_upper_bound_prop : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_3 W ≤ (6 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|)

def faltings_height_upper_bound_normalized : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_3 W ≤ (6 + δ) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C

def opaque_height_upper_bound_half_coefficient : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_2 W ≤ (1 / 2 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|)

def opaque_height_upper_bound_normalized_form : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_2 W ≤ (1 / 2 + δ) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C

def abc_conjecture_implies_szpiro_consequences : Prop := full_assumptions_bundle_extended → szpiro_conjecture_valuation_height_bounds_5 ∧ szpiro_discriminant_bound ∧ divisor_function_bound_valuation_height_bounds_5

def parametrization_bound_implies_height_upper_bounds : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → faltings_height_upper_bound_prop ∧ opaque_height_upper_bound_half_coefficient

def uniform_height_bound_implies_normalized_height_bounds : Prop := uniform_height_bound_exists_diophantine_approximation_height_bounds → faltings_height_upper_bound_normalized ∧ opaque_height_upper_bound_normalized_form

def szpiro_explicit_bound_for_integral_curves : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
      integral_height_integer_curve W ≤
        log 6 + (log K + (1 + ε) * log (36 * (curve_radical_bound W : ℝ))) / (2 * (1 - 5 * ε))

def szpiro_conjecture_implies_abc_conjecture : Prop := szpiro_conjecture_valuation_height_bounds_5 → full_assumptions_bundle_extended

def inverse_cubic_norm_integrable_on_complex_curves : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖weierstrass_cubic_polynomial W x‖⁻¹

def archimedean_height_power_inequality : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) ≤ complex_archimedean_height_factor W

def integrability_implies_archimedean_height_power_inequality : Prop := inverse_cubic_norm_integrable_on_complex_curves → archimedean_height_power_inequality

def height_bound_via_j_invariant_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    complex_archimedean_height_factor W ≤ C * curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) * (1 + log (curve_invariant_max_norm W / ‖W.Δ‖))

def integrability_of_sqrt_cubic_inverse_valuation_height_bounds_5_2 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    IntegrableOn (fun x : ℝ => (√(weierstrass_cubic_polynomial W x))⁻¹) {x : ℝ | 0 < weierstrass_cubic_polynomial W x}

def height_lower_bound_c4_c6 : Prop :=
  ∀ W : WeierstrassCurve ℝ, W.Δ ≠ 0 →
    (1 / 3) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) ≤ real_archimedean_height_factor W

def integrability_implies_height_lower_bound : Prop := integrability_of_sqrt_cubic_inverse_valuation_height_bounds_5_2 → height_lower_bound_c4_c6

def convolution_identity_for_eisenstein_series : Prop :=
  ∀ (L : PeriodPair) (n : ℕ), 4 ≤ n →
    ((2 * n + 1) * (n - 3) : ℂ) * ((2 * n - 1) * L.G (2 * n)) =
      3 * ∑ m ∈ Finset.Icc 2 (n - 2),
        ((2 * m - 1) * L.G (2 * m)) * ((2 * ((n - m : ℕ) : ℂ) - 1) * L.G (2 * (n - m)))

def lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L → ∀ ω ∈ L.lattice, ω ≠ 0 →
    curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) ≤ ‖ω‖

def convolution_implies_lattice_norm_bound_valuation_height_bounds_5_2 : Prop := convolution_identity_for_eisenstein_series → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2

def lattice_min_bound_by_height_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L →
    (1 / 2) * curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) ≤ period_lattice_covolume L

def lattice_norm_implies_min_bound : Prop := lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → lattice_min_bound_by_height_valuation_height_bounds_5_2

def weierstrass_p_surjectivity_and_fiber_structure : Prop :=
  ∀ L : PeriodPair, (∀ x : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = x) ∧
    ∀ z ∉ L.lattice, ∀ w ∉ L.lattice, L.weierstrassP z = L.weierstrassP w →
      z - w ∈ L.lattice ∨ z + w ∈ L.lattice

def height_equals_lattice_min : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L → complex_archimedean_height_factor W = period_lattice_covolume L

def surjectivity_implies_height_equals_lattice_min_valuation_height_bounds_5_3 : Prop := weierstrass_p_surjectivity_and_fiber_structure → height_equals_lattice_min

def existence_of_period_pair_valuation_height_bounds_5_2 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → ∃ L : PeriodPair, period_pair_matches_invariants W L

def height_invariance_under_variable_change_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (C : WeierstrassCurve.VariableChange ℂ),
    ‖(C • W).Δ‖ * complex_archimedean_height_factor (C • W) ^ 6 = ‖W.Δ‖ * complex_archimedean_height_factor W ^ 6

def integral_height_formulas_for_integer_curves : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    naive_height (W.baseChange ℚ) = log |(W.Δ : ℝ)| ∧
    conductor_height_valuation_height_bounds_5 (W.baseChange ℚ) = log (curve_radical_bound W) ∧
    faltings_height_valuation_height_bounds_5_2 (W.baseChange ℚ) = integral_height_integer_curve W

def height_bound_log_1729_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    12 * faltings_height_valuation_height_bounds_5_2 W ≤ faltings_height_valuation_height_bounds_5_3 W + log 1729

def conjecture_a_implies_b_valuation_height_bounds_5_3 : Prop := archimedean_height_power_inequality → height_bound_log_1729_valuation_height_bounds_5_3

def conjecture_height_bound_with_constant : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    faltings_height_valuation_height_bounds_5_3 W ≤ 12 * faltings_height_valuation_height_bounds_5_2 W + 6 * log (1 + ht (j_invariant_variant W)) + C

def conjecture_chain_a_b_c : Prop := archimedean_height_power_inequality → height_bound_via_j_invariant_valuation_height_bounds_5_3 → conjecture_height_bound_with_constant

def conjecture_height_spectrum_formula_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    faltings_height_valuation_height_bounds_5_3 W ≤ ht (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def conjecture_height_inequality_epsilon : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (ε B : ℝ), W.Δ ≠ 0 → 0 < ε →
    ε < 1 / 5 → -(1 + ε) * log 2 ≤ B →
    (W.c₄ ≠ 0 → W.c₆ ≠ 0 → ht (j_invariant_variant W / 1728) ≤ (1 + ε) * normalized_varying_places_height (j_invariant_variant W / 1728) + B) →
      (1 - 5 * ε) / 6 * faltings_height_valuation_height_bounds_5_3 W ≤ (1 + ε) * (conductor_height_valuation_height_bounds_5 W + 9) + B

def conjecture_main_chain : Prop :=
  local_bound_inequality → global_height_bounds → degenerate_curve_height_bound → conjecture_height_spectrum_formula_valuation_height_bounds_5_2 → conjecture_height_inequality_epsilon

def conjecture_implies_conjunction : Prop := conjecture_height_inequality_epsilon → height_bound_log_1729_valuation_height_bounds_5_3 → parametrization_bound_implies_height_upper_bounds ∧ uniform_height_bound_implies_normalized_height_bounds

def prime_power_epsilon_bounds : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ

def conjecture_multi_conclusion : Prop :=
  archimedean_height_power_inequality → height_lower_bound_c4_c6 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → prime_power_epsilon_bounds → curve_height_bound_by_radical →
    szpiro_conjecture_valuation_height_bounds_5 ∧ szpiro_discriminant_bound ∧ divisor_function_bound_valuation_height_bounds_5

def conjecture_conditional_result : Prop :=
  archimedean_height_power_inequality → (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → curve_coefficient_bound_via_hall ε K) → szpiro_explicit_bound_for_integral_curves

def conjecture_hypothesis_chain : Prop := archimedean_height_power_inequality → height_bound_via_j_invariant_valuation_height_bounds_5_3 → szpiro_conjecture_valuation_height_bounds_5 → curve_height_bound_by_radical

def conjecture_coprime_weierstrass_existence : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ minimal_discriminant W ∧ (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧
      curve_radical_bound W ≤ 4 * radical_diophantine_approximation_height_bounds (a * b * c)

def conjecture_coprime_implies_result : Prop := conjecture_coprime_weierstrass_existence → curve_height_bound_by_radical → full_assumptions_bundle_extended

end valuation_height_bounds_3
