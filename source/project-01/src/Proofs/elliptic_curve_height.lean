module
public import Proofs.elliptic_curve_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def elliptic_curve_height_lower_bound : Prop :=
  ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations a x y t →
    ∃ σ, 1 / 2 * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖cyclic_triple_product t σ‖

def elliptic_curve_height_conditional : Prop := four_point_difference_identities → elliptic_curve_height_lower_bound

def number_field_height_inequality_elliptic_curve_height_bound_conjecture (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (radical_diophantine_approximation_height_bounds (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (cyclic_triple_product t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def elliptic_curve_height_conjecture : Prop := elliptic_curve_height_lower_bound → number_field_valuation_bound_elliptic_curve_height_bounds_4 → four_point_difference_identities → number_field_height_inequality_elliptic_curve_height_bound_conjecture 9

def uniform_height_bound_elliptic_curve_height_bound_conjecture (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      Function.Injective t ∧
      non_unit_prime_height_sum (homogenizing_matrix t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      log_height_one_sum (homogenizing_matrix t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def uniform_height_bound_implies_constant : Prop := four_point_difference_identities → uniform_height_bound_elliptic_curve_height_bound_conjecture 50400

def discriminant_height_inequality_elliptic_curve_height_bound_conjecture : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (radical_diophantine_approximation_height_bounds m) + ((d ^ 3 + d ^ 2 : ℕ) : ℝ)

end bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure
