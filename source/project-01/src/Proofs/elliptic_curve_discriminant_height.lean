module
public import Proofs.elliptic_curve_height_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2

open diophantine_approximation_height_bounds bounded_height_framework_2.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def discriminant_height_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (radical_diophantine_approximation_height_bounds m) + C

def elliptic_curve_field_existence : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      four_root_symmetric_relations (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)

def elliptic_field_implication : Prop := four_point_difference_identities → elliptic_curve_field_existence

end bounded_height_framework_2.elliptic_curve_height_bounds_2
