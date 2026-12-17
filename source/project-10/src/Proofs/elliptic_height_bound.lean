module
public import Proofs.cross_ratio_coprime_forms
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds bounded_height_framework.cross_ratio_and_torsion_bounds IsDedekindDomain NumberField Real Module Height

def elliptic_discriminant_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          C * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + δ)

def elliptic_curve_height_bounds_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + δ)

def conj_prop_def : Prop := height_upper_bound_with_discriminant_cross_ratio_and_torsion_bounds → elliptic_discriminant_bound ∧ elliptic_curve_height_bounds_2

def four_root_symmetric_relations {K : Type} [CommRing K] (a x y : K) (t : Fin 4 → K) : Prop :=
  t 0 + t 1 + t 2 + t 3 = 0 ∧
  t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = -6 * x ∧
  t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 8 * y ∧
  t 0 * t 1 * t 2 * t 3 = -(4 * a + 3 * x ^ 2)

def cyclic_triple_product {K : Type} [CommRing K] (t : Fin 4 → K) (σ : Equiv.Perm (Fin 4)) : K :=
  (t (σ 0) - t (σ 1)) * (t (σ 1) - t (σ 2)) * (t (σ 2) - t (σ 3))

def homogenizing_matrix {K : Type} [CommRing K] (t : Fin 4 → K) : Fin 5 → Fin 2 → K :=
  ![![t 0, 1], ![t 1, 1], ![t 2, 1], ![t 3, 1], ![1, 0]]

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

def height_bound_conjecture_elliptic_curve_height_bounds_4 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (cyclic_triple_product t) ≤ non_unit_prime_height_sum (homogenizing_matrix t) + ε * log_height_one_sum (homogenizing_matrix t) +
          log |(discr F : ℝ)| + C

def height_bound_conditional_elliptic_curve_height_bounds_4 : Prop := height_upper_bound_with_discriminant_cross_ratio_and_torsion_bounds → height_bound_conjecture_elliptic_curve_height_bounds_4

def weighted_homogeneous_descent_elliptic_curve_height_bounds_4 : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), four_root_symmetric_relations a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def elliptic_curve_height_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      Function.Injective t ∧
      non_unit_prime_height_sum (homogenizing_matrix t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      log_height_one_sum (homogenizing_matrix t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def elliptic_torsion_height_bounds : Prop := four_point_difference_identities → elliptic_curve_height_bound_elliptic_curve_height_bounds_4

def logarithmic_height_upper_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (radical_diophantine_approximation_height_bounds (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (cyclic_triple_product t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C

def combined_implies_log_height_bound : Prop := complex_height_lower_bound → number_field_valuation_bound_elliptic_curve_height_bounds_4 → four_point_difference_identities → logarithmic_height_upper_bound_elliptic_curve_height_bounds_4

def conjunction_of_six_height_bounds : Prop :=
  height_bound_conjecture_elliptic_curve_height_bounds_4 → weighted_homogeneous_descent_elliptic_curve_height_bounds_4 → elliptic_curve_field_existence → discriminant_height_bound_elliptic_curve_height_bounds_4 → elliptic_curve_height_bound_elliptic_curve_height_bounds_4 → logarithmic_height_upper_bound_elliptic_curve_height_bounds_4 →
    elliptic_discriminant_bound

def imp_prop_def : Prop := elliptic_discriminant_bound → elliptic_curve_height_bounds_2

end valuation_height_bounds_4
