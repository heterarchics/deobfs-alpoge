module
public import Proofs.pythagorean_points_conjecture
public import Proofs.valuation_log_sum_conditions

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

section Defs

variable {F : Type} [Field F] [NumberField F]

def valuation_log_neg_valuation_log_height_conjectures (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def valuation_log_valuation_log_height_conjectures (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def pos_valuation_log_contrib (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (valuation_log_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def neg_valuation_log_contrib (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (valuation_log_neg_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def valuation_separated_families {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def real_line_in_complex (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def height_bound_conjecture_valuation_log_height_conjectures_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    pos_valuation_log_contrib y ≤ ht y ∧ (y ≠ 0 → neg_valuation_log_contrib y ≤ ht y)

def local_height_inequality_valuation_log_height_conjectures_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → valuation_separated_families v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, valuation_log_neg_valuation_log_height_conjectures v (z - p i) + valuation_log_valuation_log_height_conjectures v z + ∑ i, valuation_log_neg_valuation_log_height_conjectures v (w - q i) + valuation_log_valuation_log_height_conjectures v w

open scoped Classical in
def height_approximation_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        binomial_bounds_conjunction (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def main_theorem_from_lemmas : Prop := height_bound_conjecture_valuation_log_height_conjectures_2 → local_height_inequality_valuation_log_height_conjectures_2 → height_approximation_conjecture

def bounded_height_conjecture_valuation_log_height_conjectures : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], congruence_symmetry F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def second_main_implication_valuation_log_height_conjectures : Prop :=
  height_approximation_conjecture → valuation_height_bounds_4.height_galois_invariance → valuation_height_bounds_4.height_triangle_inequality_valuation_height_bounds_5_2 → bounded_height_conjecture_valuation_log_height_conjectures

def vanishing_polynomial_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], congruence_symmetry F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def bounded_implies_vanishing_valuation_log_height_conjectures : Prop := bounded_height_conjecture_valuation_log_height_conjectures → vanishing_polynomial_conjecture

def exists_quadratic_field_with_conjugation_negating_sqrt_valuation_log_height_conjectures_2 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def bivariate_poly_vanishing_on_conjugate_pair : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def main_implication_chain : Prop :=
  exists_quadratic_field_with_conjugation_negating_sqrt_valuation_log_height_conjectures_2 → bivariate_poly_vanishing_on_conjugate_pair → vanishing_polynomial_conjecture → quadratic_approx_implies_rational_pythagorean

def rational_implies_real_pythagorean_points : Prop := rational_pythagorean_points_conjecture → real_pythagorean_points_conjecture

def real_implies_unit_square_pythagorean : Prop := real_pythagorean_points_conjecture → unit_square_pythagorean_conjecture

def high_degree_finite_rational_points : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def implies_high_degree_finite_rational_points : Prop := three_ideal_height_bound → high_degree_finite_rational_points

def complex_set_real_infinite_nonreal_bounded : Prop :=
  ∀ S : Set ℂ, valuation_height_bounds_4.pairwise_rational_distance S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def implication_to_valuation_log_height_conjectures_2 : Prop := high_degree_finite_rational_points → complex_set_real_infinite_nonreal_bounded

def complex_set_line_infinite_complement_bounded : Prop :=
  ∀ S : Set ℂ, valuation_height_bounds_4.pairwise_rational_distance S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ real_line_in_complex a b c).Infinite → (S \ real_line_in_complex a b c).encard ≤ 4

def implication_to_valuation_log_height_conjectures_3 : Prop := complex_set_real_infinite_nonreal_bounded → complex_set_line_infinite_complement_bounded

def complex_set_sphere_infinite_complement_bounded : Prop :=
  ∀ S : Set ℂ, valuation_height_bounds_4.pairwise_rational_distance S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def implication_to_valuation_log_height_conjectures_4 : Prop := complex_set_line_infinite_complement_bounded → complex_set_sphere_infinite_complement_bounded

def line_and_sphere_bounds_conjunction : Prop :=
  complex_set_line_infinite_complement_bounded → complex_set_sphere_infinite_complement_bounded → line_intersection_complement_bound ∧ sphere_intersection_complement_bound

end valuation_height_bounds_4.valuation_log_height_conjectures
