module
public import Proofs.power_divisibility_density

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real Filter NumberField IsDedekindDomain Module diophantine_approximation_height_bounds

def content_one_polynomials {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ q : MvPolynomial (Fin n) ℚ, (∀ i, q ∣ (G i).map (Int.castRingHom ℚ)) → IsUnit q

open scoped Classical in
def count_large_prime_divisors {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) (z : ℕ)
    (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)}

def density_bound_content_one (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), content_one_polynomials G →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
      box_symmetric_with_width X η a b → (count_large_prime_divisors G z a b : ℝ) ≤ C / z * #(Icc a b)

def density_bound_all_dimensions : Prop := ∀ n, density_bound_content_one n

open scoped Classical in
def schmidt_subspace_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ C : ℝ,
    (∀ (p : ℕ) (a b : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((b i - a i : ℤ) : ℝ)) →
        (#{y ∈ Icc a b | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ C * #(Icc a b) / p) ∧
    (∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      (#{y ∈ Icc a b | MvPolynomial.eval y R = 0} : ℝ) ≤ C * #(Icc a b) / L)

def lifting_to_renamed_polynomial : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), content_one_polynomials G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ),
      R ≠ 0 ∧ ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

open scoped Classical in
def mixed_density_bound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ), R ≠ 0 →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin (n + 1) → ℤ,
      box_symmetric_with_width X η a b →
        (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
            (∃ j, ¬ (p : ℤ) ∣
              MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
            (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤ C / z * #(Icc a b)

def subspace_implies_mixed_bound_valuation_height_bounds_5_2 : Prop := schmidt_subspace_bound_valuation_height_bounds_5_3 → mixed_density_bound

def induction_step_density : Prop :=
  ∀ n, density_bound_content_one n → density_bound_content_one (n + 1)

def lifting_mixed_implies_induction : Prop :=
  lifting_to_renamed_polynomial → mixed_density_bound → induction_step_density

def induction_implies_all : Prop := induction_step_density → density_bound_all_dimensions

def valuation_bound_from_discriminant_valuation_height_bounds_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (α : K) (f u v : ℤ[X]) (D m : ℤ) (p : ℕ), p.Prime →
    aeval α f = 0 → u * f + v * derivative f = Polynomial.C D →
    ¬ (p : ℤ) ∣ D * f.leadingCoeff → (p : ℤ) ^ 2 ∣ f.eval m →
      ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (α - m) < 1 →
        w.valuation K (α - m) ≤ WithZero.exp (-2)

def irreducible_factor_valuation_existence : Prop :=
  ∀ (f : ℤ[X]) (m : ℤ) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → (p : ℤ) ∣ f.eval m →
    f.eval m ≠ 0 → ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
      ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
        ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (α - m) < 1

def diophantine_approximation_bound_valuation_height_bounds_5_5 : Prop :=
  ∀ (s J : ℕ), ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤ 3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + C

def prior_result_implies_approximation : Prop := sublinear_error_vojta_conjecture → diophantine_approximation_bound_valuation_height_bounds_5_5

def height_bound_from_minimal_polynomial : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ c * log X

def discriminant_bound_from_minimal_polynomial : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ c * log X

open scoped Classical in
def squarefree_divisor_count_bound_valuation_height_bounds_5 : Prop :=
  ∀ (r : ℕ) (A η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ j₀

def main_theorem_univariate : Prop :=
  valuation_bound_from_discriminant_valuation_height_bounds_5 → irreducible_factor_valuation_existence → diophantine_approximation_bound_valuation_height_bounds_5_5 → height_bound_from_minimal_polynomial →
    discriminant_bound_from_minimal_polynomial → squarefree_divisor_count_bound_valuation_height_bounds_5

open scoped Classical in
def squarefree_density_bound_valuation_height_bounds_5 : Prop :=
  ∀ (r : ℕ) (A η δ : ℝ), 0 < η → 0 < δ → ∃ z₀ : ℕ, ∀ z ≥ z₀, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D a : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
        (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

def main_theorem_univariate_density : Prop :=
  prime_square_divisor_counting → set_covering_inequality → squarefree_divisor_count_bound_valuation_height_bounds_5 → squarefree_density_bound_valuation_height_bounds_5

def multivariate_squarefree_factorization : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
      F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
      Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
      content_one_polynomials ![MvPolynomial.rename Fin.succ c, F₁] ∧
      ∀ q : MvPolynomial (Fin n) ℚ,
        MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q

def multivariate_bezout_for_squarefree : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      content_one_polynomials ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁]

def multivariate_bezout_step : Prop := bezout_separable_polynomial_local_density_root_counting → multivariate_bezout_for_squarefree

def squarefree_result_n_variables (n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, Squarefree (F.map (Int.castRingHom ℚ)) → box_upper_density_bound_multivar F

def squarefree_result_induction_step_valuation_height_bounds_5_2 : Prop := ∀ n, squarefree_result_n_variables n → squarefree_result_n_variables (n + 1)

def multivariate_induction_chain_proposition : Prop :=
  density_bound_all_dimensions → squarefree_density_bound_valuation_height_bounds_5 → multivariate_squarefree_factorization → multivariate_bezout_for_squarefree →
    squarefree_result_induction_step_valuation_height_bounds_5_2

def squarefree_result_all_n : Prop := ∀ n, squarefree_result_n_variables n

def squarefree_result_by_induction : Prop := squarefree_result_induction_step_valuation_height_bounds_5_2 → squarefree_result_all_n

def conjecture_statement : Prop := squarefree_implies_property → squarefree_result_all_n → squarefree_polynomial_property

end valuation_height_bounds_4.residue_field_derivations
