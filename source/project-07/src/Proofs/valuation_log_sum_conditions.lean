module
public import Proofs.rational_distance_vojta

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

section Defs

variable {F : Type} [Field F] [NumberField F]

def large_valuation_log_sum (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F y),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def small_valuation_log_sum (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def square_norm_difference_property (τ : F ≃ₐ[ℚ] F) (T : Set F) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ q : ℚ, (x - y) * τ (x - y) = (q : F) ^ 2

open scoped Classical in
def orbit_union_finset (τ : F ≃ₐ[ℚ] F) {n : ℕ} (p : Fin n → F) : Finset F :=
  Finset.univ.image p ∪ Finset.univ.image (fun i => τ (p i))

open scoped Classical in
def product_of_minimal_polynomials {n : ℕ} (p : Fin n → F) : ℚ[X] :=
  ∏ m ∈ Finset.univ.image (fun i => minpoly ℚ (p i)), m

def vanishing_multivariate_condition (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F) :
    Prop :=
  square_norm_difference_property τ T ∧ Function.Injective p ∧ (∀ i, p i ∈ T) ∧
    ∀ i, MvPolynomial.eval ![p i, τ (p i)] P = 0

end Defs

def squarefree_divisibility_condition (D m : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ¬ (p : ℤ) ∣ D → (p : ℤ) ^ 2 ∣ m

def good_evaluations_condition (g : ℤ[X]) (J : ℕ) : Prop :=
  ∀ i < J, g.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition g.discr (g.eval (i : ℤ))

def falling_factorial_polynomial (J : ℕ) : ℚ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℚ))

def nonzero_element_height_upper_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → small_valuation_log_sum y ≤ ht y / 2

def element_height_lower_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), large_valuation_log_sum y ≤ ht y

def integer_finite_height_log_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 →
    finite_height_of_element (n : F) ≤ Real.log |(n : ℝ)|

def height_triangle_inequality_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : F), ht (x - y) ≤ ht x + ht y + Real.log 2

def natural_number_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ht (n : F) ≤ Real.log (n + 1)

def height_nonnegativity_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), 0 ≤ ht x

def embedding_height_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (φ : F →+* ℂ) (x : F), Real.log (max 1 ‖φ x‖) ≤ finrank ℚ F * ht x

def height_galois_invariance : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (x : F), ht (τ x) = ht x

def bivariate_polynomial_height_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F), ∃ C : ℝ, ∀ z w : F,
    ht (MvPolynomial.eval ![z, w] P) ≤ P.totalDegree * (ht z + ht w) + C

def valuation_discriminant_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)), g.Monic → aeval x g = 0 →
    g.eval i ≠ 0 → squarefree_divisibility_condition g.discr (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (g.discr : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def falling_factorial_separable : Prop :=
  ∀ J : ℕ, (falling_factorial_polynomial J).Separable ∧ (falling_factorial_polynomial J).natDegree = J

def monic_polynomial_root_height_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (g : ℤ[X]) (x : F) (J : ℕ), g.Monic → g.discr ≠ 0 → aeval x g = 0 →
    good_evaluations_condition g J →
    defect_sum (falling_factorial_polynomial J) x ≤
      Real.log |(g.discr : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def main_theorem_hypotheses_valuation_height_bounds_5_2 : Prop :=
  nonzero_element_height_upper_bound → integer_finite_height_log_bound → valuation_discriminant_bound_valuation_height_bounds_5 → monic_polynomial_root_height_inequality

def height_discriminant_bound_valuation_height_bounds_5 : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (g : ℤ[X]) (x : F), g.Monic → g.discr ≠ 0 →
    aeval x g = 0 → good_evaluations_condition g J → ((J : ℝ) / 2 - 2) * ht x ≤
      Real.log |(g.discr : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def main_theorem_implication_1 : Prop :=
  sublinear_error_vojta_conjecture → falling_factorial_separable → monic_polynomial_root_height_inequality → height_triangle_inequality_valuation_height_bounds_5_2 → natural_number_height_bound →
    height_discriminant_bound_valuation_height_bounds_5

def field_discriminant_upper_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (B : ℝ), 1 ≤ B → IsIntegral ℤ x →
    IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ →
    (∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) →
      Real.log |(NumberField.discr F : ℝ)| ≤
        finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B)

def polynomial_discriminant_upper_bound : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), g.Monic → 1 ≤ B →
    (∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B) →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log (2 * B)

def root_magnitude_bounded : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, ∃ B : ℝ, ∀ g : ℤ[X], g.Monic → g.natDegree ≤ r →
    g.discr ≠ 0 →
    good_evaluations_condition g J → ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B

def main_theorem_implication_2 : Prop :=
  height_discriminant_bound_valuation_height_bounds_5 → embedding_height_bound_valuation_height_bounds_5 → height_nonnegativity_valuation_height_bounds_5 → field_discriminant_upper_bound_valuation_height_bounds_5_3 →
    polynomial_discriminant_upper_bound →
    root_magnitude_bounded

def monic_polynomials_finite : Prop :=
  ∀ (r : ℕ) (B : ℝ),
    {g : ℤ[X] | g.Monic ∧ g.natDegree ≤ r ∧
      ∀ z : ℂ, aeval z g = 0 → ‖z‖ ≤ B}.Finite

def discriminant_translation_invariant_valuation_height_bounds_5_2 : Prop := ∀ (g : ℤ[X]) (k : ℤ), (g.comp (X + C k)).discr = g.discr

def separable_iff_nonzero_discriminant_valuation_height_bounds_5_2 : Prop :=
  ∀ f : ℤ[X], f.Monic → ((f.map (Int.castRingHom ℚ)).Separable ↔ f.discr ≠ 0)

def main_theorem_implication_3 : Prop :=
  root_magnitude_bounded → monic_polynomials_finite → discriminant_translation_invariant_valuation_height_bounds_5_2 → separable_iff_nonzero_discriminant_valuation_height_bounds_5_2 → monic_polynomial_evaluation_nonrepresentability

def main_theorem_implication_4 : Prop := separable_iff_nonzero_discriminant_valuation_height_bounds_5_2 → monic_polynomial_evaluation_nonrepresentability → quadratic_recurrence_characterization

def monic_factor_with_nonzero_discriminant : Prop :=
  ∀ f : ℤ[X], f.Monic → 1 ≤ f.natDegree →
    ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧
    g.discr ≠ 0 ∧ g ∣ f ∧ f ∣ g ^ f.natDegree

def eval_divisibility_condition : Prop :=
  ∀ (r : ℕ) (f g : ℤ[X]) (k y : ℤ), g.Monic → 2 ≤ g.natDegree → g.discr ≠ 0 →
    f.natDegree = r → g ∣ f → f ∣ g ^ r → f.eval k = y ^ r → f.eval k ≠ 0 →
      squarefree_divisibility_condition g.discr (g.eval k)

def main_theorem_implication_5 : Prop :=
  root_magnitude_bounded → monic_polynomials_finite → discriminant_translation_invariant_valuation_height_bounds_5_2 → monic_factor_with_nonzero_discriminant → eval_divisibility_condition →
    monic_power_detection

def pairwise_rational_distance (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, ‖z - w‖ = (q : ℝ)

def rational_distance_set_is_algebraic : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
    ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def complex_set_dichotomy : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S →
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 1 ∧
      ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0) ∨
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), finrank ℚ K = 2 ∧ a ≠ 0 ∧
      (∀ x ∈ K, starRingEnd ℂ x ∈ K) ∧ (∃ x ∈ K, starRingEnd ℂ x ≠ x) ∧
      (∀ z ∈ S, a * z + b ∈ K) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        ∃ q : ℚ, a * (z - w) * starRingEnd ℂ (a * (z - w)) = (q : ℂ) ^ 2

def quadratic_field_galois_vanishing_polynomial : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl → ∀ T : Set F,
    square_norm_difference_property τ T → ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧
      ∀ x ∈ T, MvPolynomial.eval ![x, τ x] P = 0

def main_implication_chain_valuation_height_bounds_5_3 : Prop := complex_set_dichotomy → quadratic_field_galois_vanishing_polynomial → rational_distance_set_is_algebraic

def rational_distance_set_implies_polynomial_vanishing : Prop := rational_distance_set_is_algebraic → nonzero_poly_vanishing_on_set

def polynomial_vanishing_implies_set_not_dense : Prop := nonzero_poly_vanishing_on_set → set_not_dense

def bounded_finite_set_polynomial_degree : Prop :=
  ∀ (F : Type) [Field F] (s : Finset (F × F)), s.card ≤ 100 → ∃ P : MvPolynomial (Fin 2) F,
    P ≠ 0 ∧ P.totalDegree ≤ 13 ∧ ∀ p ∈ s, MvPolynomial.eval ![p.1, p.2] P = 0

def separable_polynomial_factorization_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = 2 → ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (n : ℕ) (p : Fin n → F),
    (product_of_minimal_polynomials p).Separable ∧ (product_of_minimal_polynomials p).natDegree = (orbit_union_finset τ p).card ∧
      ∀ z : F, aeval z (product_of_minimal_polynomials p) = ∏ ρ ∈ orbit_union_finset τ p, (z - ρ)

def valuation_galois_square_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (τ : F ≃ₐ[ℚ] F) (v : HeightOneSpectrum (𝓞 F)) (w : F) (q : ℚ),
    w * τ w = (q : F) ^ 2 → v.valuation F w = WithZero.exp (-1) → v.valuation F (τ w) ≠ 1

def valuation_polynomial_perturbation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
      (P : MvPolynomial (Fin 2) F) (v : HeightOneSpectrum (𝓞 F)) (a b a' b' : F),
    (∀ m, v.valuation F (P.coeff m) ≤ 1) → v.valuation F a ≤ 1 → v.valuation F b ≤ 1 →
      v.valuation F a' ≤ 1 → v.valuation F b' ≤ 1 → v.valuation F (a - a') < 1 →
        v.valuation F (b - b') < 1 → MvPolynomial.eval ![a', b'] P = 0 →
          v.valuation F (MvPolynomial.eval ![a, b] P) < 1

open scoped Classical in
def height_bound_conjectures : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), vanishing_multivariate_condition τ T p P →
      ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) → MvPolynomial.eval ![z, τ z] P ≠ 0 →
        defect_sum (product_of_minimal_polynomials p) z ≤ large_valuation_log_sum z + large_valuation_log_sum (τ z) +
          finite_height_of_element (MvPolynomial.eval ![z, τ z] P) + ∑ i, ht (z - p i) / 2 +
            ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ) + C

def five_hypotheses_imply_height_bound_with_poles : Prop :=
  nonzero_element_height_upper_bound → finite_height_le_height → valuation_galois_square_bound → valuation_polynomial_perturbation →
    separable_polynomial_factorization_valuation_height_bounds_5 → height_bound_conjectures

def height_bound_degree_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 →
    ∀ τ : F ≃ₐ[ℚ] F, τ ≠ AlgEquiv.refl →
    ∀ (T : Set F) (p : Fin 100 → F) (P : MvPolynomial (Fin 2) F), vanishing_multivariate_condition τ T p P →
      P.totalDegree ≤ 13 → ∃ C : ℝ, ∀ z ∈ T, (∀ i, z ≠ p i ∧ z ≠ τ (p i)) →
        MvPolynomial.eval ![z, τ z] P ≠ 0 → ht z ≤ C

def ten_hypotheses_imply_degree_13_height_bound : Prop :=
  quadratic_field_conjecture → height_bound_conjectures → separable_polynomial_factorization_valuation_height_bounds_5 → element_height_lower_bound → finite_height_le_height →
    bivariate_polynomial_height_bound_valuation_height_bounds_5 → height_galois_invariance → height_triangle_inequality_valuation_height_bounds_5_2 → height_nonnegativity_valuation_height_bounds_5 → height_bound_degree_13

def main_implication_chain_6_valuation_height_bounds_5 : Prop := bounded_finite_set_polynomial_degree → height_bound_degree_13 → quadratic_field_galois_vanishing_polynomial

end valuation_height_bounds_4
