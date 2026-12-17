module
public import Proofs.elliptic_discriminant_height

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def four_point_difference_identities : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    four_root_symmetric_relations a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)

def complex_height_lower_bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖cyclic_triple_product t σ‖

def identities_imply_complex_bound : Prop := four_point_difference_identities → complex_height_lower_bound

def number_field_valuation_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      local_deficiency v (cyclic_triple_product t σ) + local_deficiency v ((radical_diophantine_approximation_height_bounds (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        local_deficiency v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * local_deficiency v (6 : F)

def identities_imply_valuation_bound : Prop := four_point_difference_identities → number_field_valuation_bound_elliptic_curve_height_bounds_4

def logarithmic_height_upper_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (radical_diophantine_approximation_height_bounds (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (cyclic_triple_product t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def combined_implies_log_height_bound : Prop := complex_height_lower_bound → number_field_valuation_bound_elliptic_curve_height_bounds_4 → four_point_difference_identities → logarithmic_height_upper_bound_elliptic_curve_height_bounds_4

end bounded_height_framework_2.elliptic_curve_height_bounds_2
