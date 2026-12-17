module
public import Proofs.torsion_height_bound_3

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module PowerSeries Matrix

noncomputable def bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ k, MvPolynomial.C (b k) * MvPolynomial.X 0 ^ (k.1 : ℕ) * MvPolynomial.X 1 ^ (k.2 : ℕ)

def divisibility_condition_valuation_height_bounds_5 (p M : ℕ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧), cm_point_condition p j₀ u →
    modular_equation_condition (j₀ : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] B

def bounded_coefficients_valuation_height_bounds_5 (H : ℝ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m, ∃ z : ℤ, B.coeff m = z ∧ |(z : ℝ)| ≤ H

def height_sum_inequality_valuation_height_bounds_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : L) (S : Finset (HeightOneSpectrum (𝓞 L))), x ≠ 0 →
    ∑ w ∈ S, (max (local_deficiency w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ Height.logHeight₁ x

def uniqueness_mod_p_valuation_height_bounds_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ : ℤ) (u u' : K), p.Prime →
    cm_point_condition p j₀ u → cm_point_condition p j₀ u' → u' = u ∨ u' * u = 1

def matrix_kernel_equivalence_valuation_height_bounds_5_3 : Prop :=
  integer_polynomial_approximation_valuation_height_bounds_5 → uniqueness_mod_p_valuation_height_bounds_5 → ∀ p D M : ℕ, p.Prime → security_parameter_bound ≤ p → D ≤ 10 ^ 9 →
    M ≤ 10 ^ 16 → ∃ A : Matrix (Fin (4 * M)) (Fin (D + 1) × Fin (D + 1)) ℤ,
      (∀ i k, |(A i k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧ ∀ b : Fin (D + 1) × Fin (D + 1) → ℚ,
        (A.map (Int.cast : ℤ → ℚ)) *ᵥ b = 0 ↔ divisibility_condition_valuation_height_bounds_5 p M (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b)

def existence_bounded_polynomial : Prop :=
  integer_polynomial_approximation_valuation_height_bounds_5 → uniqueness_mod_p_valuation_height_bounds_5 → matrix_kernel_equivalence_valuation_height_bounds_5_3 → ∀ p : ℕ, p.Prime → security_parameter_bound ≤ p →
    ∃ B : MvPolynomial (Fin 2) ℚ, B ≠ 0 ∧ (∀ i, B.degreeOf i < 10 ^ 5) ∧
      bounded_coefficients_valuation_height_bounds_5 ((p : ℝ) ^ 10 ^ 11) B ∧ divisibility_condition_valuation_height_bounds_5 p (10 ^ 9) B

def valuation_bound_aeval_valuation_height_bounds_5_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (B : MvPolynomial (Fin 2) ℚ) (H : ℝ) (M : ℕ) (j₀ : ℤ) (φ : L⟦X⟧) (x y : L),
    bounded_coefficients_valuation_height_bounds_5 H B →
    (X : L⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : L) + X, C (j₀ : L) + φ] B →
    (∀ μ, w.valuation L (coeff μ φ) ≤ 1) → w.valuation L (x - j₀) < 1 →
    (∀ μ, w.valuation L (y - j₀ - (trunc μ φ).eval (x - j₀)) ≤ w.valuation L (x - j₀) ^ μ) →
      w.valuation L (MvPolynomial.aeval ![x, y] B) ≤ w.valuation L (x - j₀) ^ M

def integer_kernel_spanning : Prop :=
  ∀ (R : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (Fin R) ι ℤ) (H : ℝ), 1 ≤ H →
    (∀ i k, |(A i k : ℝ)| ≤ H) → ∃ s : Finset (ι → ℤ),
      (∀ v ∈ s, A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ ((R + 1) * H) ^ R) ∧
      ∀ b : ι → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ b = 0 →
        b ∈ Submodule.span ℚ ((fun v : ι → ℤ => fun k => (v k : ℚ)) '' (s : Set (ι → ℤ)))

def coprime_factor_existence : Prop :=
  integer_polynomial_approximation_valuation_height_bounds_5 → nonvanishing_over_complex → vanishing_implies_zero_valuation_height_bounds_5 → uniqueness_mod_p_valuation_height_bounds_5 → matrix_kernel_equivalence_valuation_height_bounds_5_3 →
    ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → security_parameter_bound ≤ p → B ≠ 0 →
      (∀ i, B.degreeOf i < 10 ^ 5) → ∃ b,
        divisibility_condition_valuation_height_bounds_5 p (3 * 10 ^ 15) (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (2 * 10 ^ 8) b) ∧
          IsRelPrime (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 (2 * 10 ^ 8) b) B

def bounded_coprime_polynomial : Prop :=
  integer_polynomial_approximation_valuation_height_bounds_5 → nonvanishing_over_complex → vanishing_implies_zero_valuation_height_bounds_5 → uniqueness_mod_p_valuation_height_bounds_5 → matrix_kernel_equivalence_valuation_height_bounds_5_3 → integer_kernel_spanning →
    coprime_factor_existence → ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → security_parameter_bound ≤ p →
      B ≠ 0 → (∀ i, B.degreeOf i < 10 ^ 5) → ∃ A : MvPolynomial (Fin 2) ℚ,
        (∀ i, A.degreeOf i ≤ 2 * 10 ^ 8) ∧ bounded_coefficients_valuation_height_bounds_5 ((p : ℝ) ^ 10 ^ 33) A ∧
          divisibility_condition_valuation_height_bounds_5 p (3 * 10 ^ 15) A ∧ IsRelPrime A B

def log_height_bounds_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : Polynomial ℤ) (x : L), f ≠ 0 →
    Polynomial.aeval x f = 0 → ht x ≤ log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

def resultant_coefficient_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (A B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ), 1 ≤ H → IsRelPrime A B →
    (∀ i, A.degreeOf i ≤ D) → (∀ i, B.degreeOf i ≤ D) → bounded_coefficients_valuation_height_bounds_5 H A →
    bounded_coefficients_valuation_height_bounds_5 H B → ∃ f : Polynomial ℤ, f ≠ 0 ∧
      (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ≤ (4 * (D + 1) ^ 2 * H) ^ (2 * D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : K), MvPolynomial.aeval ![x, y] A = 0 →
        MvPolynomial.aeval ![x, y] B = 0 → Polynomial.aeval x f = 0

def polynomial_homogenization_height : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ) (x y : L),
    1 ≤ H → (∀ i, B.degreeOf i ≤ D) → bounded_coefficients_valuation_height_bounds_5 H B →
      ht (MvPolynomial.aeval ![x, y] B) ≤ Real.log H + 2 * Real.log (D + 1) + D * (ht x + ht y)

def main_conclusion_valuation_height_bounds_5_3 : Prop :=
  modified_c4_height_bound → integer_polynomial_approximation_valuation_height_bounds_5 → nonvanishing_over_complex → vanishing_implies_zero_valuation_height_bounds_5 → p_adic_approximation_statement_valuation_height_bounds_5 →
    height_sum_inequality_valuation_height_bounds_5 → uniqueness_mod_p_valuation_height_bounds_5 → matrix_kernel_equivalence_valuation_height_bounds_5_3 → existence_bounded_polynomial → valuation_bound_aeval_valuation_height_bounds_5_3 →
    integer_kernel_spanning → coprime_factor_existence → bounded_coprime_polynomial → log_height_bounds_2 → resultant_coefficient_bound_valuation_height_bounds_5_3 → polynomial_homogenization_height →
      torsion_point_height_bound_valuation_height_bounds_5_3

end valuation_height_bounds_4
