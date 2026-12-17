module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module
open scoped Classical

def k_mod_a_conductor_value (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def local_height_contribution_modular_forms_eisenstein_galois {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ local_deficiency v x then k_mod_a_conductor_value k (local_deficiency v x) (local_deficiency v (x - 1728)) else 0

def finite_place_log_bounds : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (local_deficiency w j) - 144 * local_deficiency w (p : L) + g w ≤ local_deficiency w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def local_inequality_c4_c6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ local_deficiency w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ local_deficiency w Δ) → 0 ≤ local_deficiency w (y ^ 24 / Δ ^ (2 * k)) →
      (k_mod_a_conductor_value k (local_deficiency w (c₄ ^ 3 / Δ)) (local_deficiency w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ local_deficiency w (y ^ 24 / Δ ^ (2 * k))

def cyclotomic_different_ideal : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def spectrum_restriction_valuation : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      local_deficiency w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * local_deficiency v x

def height_sum_monotonicity : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (local_height_contribution_modular_forms_eisenstein_galois m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (local_height_contribution_modular_forms_eisenstein_galois m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def basic_height_estimates_modular_forms_eisenstein_galois_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (local_deficiency v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def main_height_bound_for_curve : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ local_deficiency v (j_invariant_variant W) → (3 : ℤ) ∣ local_deficiency v W.Δ) →
    j_point_height (j_invariant_variant W) ≤ 1 / p * ht (j_invariant_variant W) + log p →
    (∑ᶠ v, (local_height_contribution_modular_forms_eisenstein_galois (6 * p) k (j_invariant_variant W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (j_invariant_variant W) + 444 * log p →
      normalized_varying_places_height (j_invariant_variant W / 1728) ≤ (23 / 24 + 1 / p) * ht (j_invariant_variant W) + 50 * log p

def log_valuation_index : Prop := basic_height_estimates_modular_forms_eisenstein_galois_3 → main_height_bound_for_curve

def height_one_valuation_bounds : Prop :=
  finite_place_log_bounds → local_inequality_c4_c6 → cyclotomic_different_ideal → spectrum_restriction_valuation → height_sum_monotonicity → main_height_bound_for_curve →
    implication_to_conclusion_valuation_height_bounds_5

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
