module
public import Proofs.elliptic_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

def generalized_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, height_bound_property_diophantine_approximation_height_bounds n ε C) → ∀ (a b X Y : ℤ) (d : ℕ),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → no_high_power_divisibility a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 →
      log (max |(X : ℝ)| ((d : ℝ) ^ 2)) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        4 * (1 + ε) * (log (discriminant_radical_bound_valuation_height_bounds_5 a (4 * a ^ 3 + 27 * b ^ 2)) + log (radical_diophantine_approximation_height_bounds d) + 100) + 4 * C

def minimal_model_height_bound : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, height_bound_property_diophantine_approximation_height_bounds n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → log (max |(x : ℝ)| 1) ≤
      (23 / 6 + 4 * ε) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) + 420 * (1 + ε) + 4 * C

def cross_ratio_component {K : Type} [Field K] (t : Fin 4 → K) (i : Fin 4) : K :=
  (t (i + 1) - t (i + 2)) / (t (i + 3) - t (i + 2))

def complex_height_product_bound : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations a x y t →
    max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) * max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤
      128 * ∏ i, max ‖t (i + 1) - t (i + 2)‖ ‖t (i + 3) - t (i + 2)‖

def valuation_sum_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b X Y : ℤ) (d : ℕ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → no_high_power_divisibility a b → 0 < d → IsCoprime X d →
    Y ^ 2 = X ^ 3 + a * d ^ 4 * X + b * d ^ 6 → four_root_symmetric_relations ((a * d ^ 4 : ℤ) : F) X Y t →
    ∀ v : HeightOneSpectrum (𝓞 F),
      ∑ i, min (local_deficiency v (t (i + 1) - t (i + 2))) (local_deficiency v (t (i + 3) - t (i + 2))) ≤
        2 * local_deficiency v (d : F) + 4 * local_deficiency v ((radical_diophantine_approximation_height_bounds (Int.gcd a b) : ℕ) : F) + 12 * local_deficiency v (6 : F)

def main_implication_step_valuation_height_bounds_5 : Prop :=
  four_point_difference_identities → elliptic_curve_field_existence → complex_height_product_bound → valuation_sum_bound_valuation_height_bounds_5 →
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
        log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (radical_diophantine_approximation_height_bounds m) + 80)) → generalized_height_bound_valuation_height_bounds_5_3

def generalized_to_minimal_model_height_bound : Prop := generalized_height_bound_valuation_height_bounds_5_3 → minimal_model_height_bound

def elliptic_curve_height_bound_valuation_height_bounds_5_8 : Prop :=
  ∀ ε C : ℝ, 0 < ε → (∀ n ≤ 24, height_bound_property_diophantine_approximation_height_bounds n ε C) → ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b →
      log (max |(x : ℝ)| 1) + (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) ≤
        3 * (1 + ε) * (log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + 150) + 4 * C

def discriminant_height_inequality_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ 24 → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ finrank ℚ F * (log (radical_diophantine_approximation_height_bounds m) + 80)

open scoped Classical in
def local_valuation_elliptic_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
    (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 → ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 → local_deficiency v (p : F) = 2 ∧
      (Finset.univ.filter fun i : Fin 4 => v.valuation F (cross_ratio_component t i) ≠ 1 ∨
        v.valuation F (cross_ratio_component t i - 1) ≠ 1).card = 2 ∧
      ∀ i, min (local_deficiency v (t (i + 1) - t (i + 2))) (local_deficiency v (t (i + 3) - t (i + 2))) = 0

def main_chain_to_elliptic_bound : Prop :=
  four_point_difference_identities → elliptic_curve_field_existence → complex_height_product_bound → discriminant_height_inequality_valuation_height_bounds_5 → local_valuation_elliptic_condition →
    elliptic_curve_height_bound_valuation_height_bounds_5_8

end valuation_height_bounds_4
