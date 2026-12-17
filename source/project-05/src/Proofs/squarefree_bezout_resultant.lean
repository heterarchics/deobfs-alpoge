module
public import Proofs.root_separation_degree_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real NumberField IsDedekindDomain Module diophantine_approximation_height_bounds valuation_height_bounds_4

def squarefree_counting_bound_local_density_root_counting_2 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, bounded_multivariate_polynomial_local_density_root_counting e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, box_symmetric_with_width X (1 / ((a : ℝ) + 1)) lo hi →
        |(count_k_power_free_values F k lo hi : ℝ) - infimum_density F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def uniform_squarefree_bound : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, separable_root_separation_bound C → squarefree_counting_bound_local_density_root_counting_2 (recursive_bound_expression C)

def computable_X0_from_C : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      recursive_bound_expression C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def degree_bound_product_local_density_root_counting : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), bounded_multivariate_polynomial_local_density_root_counting e₁ H₁ P → bounded_multivariate_polynomial_local_density_root_counting e₂ H₂ Q →
    bounded_multivariate_polynomial_local_density_root_counting (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def degree_bound_factor_local_density_root_counting_3 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → bounded_multivariate_polynomial_local_density_root_counting e H F →
    bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting n e H) A

def two_poly_bezout_resultant : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), content_one_polynomials ![A, B] →
    bounded_multivariate_polynomial_local_density_root_counting e H A → bounded_multivariate_polynomial_local_density_root_counting e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        bounded_multivariate_polynomial_local_density_root_counting (quadratic_degree_bound e) (iterated_polynomial_bound n e H) R

def two_poly_bezout_from_hypothesis : Prop := degree_bound_product_local_density_root_counting → two_poly_bezout_resultant

def multi_poly_bezout_resultant : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), content_one_polynomials G →
    (∀ i, bounded_multivariate_polynomial_local_density_root_counting e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        bounded_multivariate_polynomial_local_density_root_counting (scaled_quadratic_bound_local_density_root_counting s e) (recursive_bound_base s n e H) R

def multi_poly_bezout_chain : Prop :=
  degree_bound_product_local_density_root_counting → degree_bound_factor_local_density_root_counting_3 → two_poly_bezout_resultant → multi_poly_bezout_resultant

open scoped Classical in
def schwartz_zippel_bound_local_density_root_counting_3 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          power_two_times_e_plus_one n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ power_two_times_e_plus_one n e * #(Icc lo hi) / L)

open scoped Classical in
def prime_divisor_zero_count_bound_local_density_root_counting : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E group_local_satisfiability e : ℕ),
    R ≠ 0 → bounded_multivariate_polynomial_local_density_root_counting E group_local_satisfiability R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (exponential_bound_z_a n E group_local_satisfiability a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        box_symmetric_with_width X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            linear_bound_in_e_a n E group_local_satisfiability e a / z * #(Icc lo hi)

def prime_divisor_from_schwartz_zippel : Prop := schwartz_zippel_bound_local_density_root_counting_3 → prime_divisor_zero_count_bound_local_density_root_counting

def zero_count_parametric_bound (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), content_one_polynomials G →
    (∀ i, bounded_multivariate_polynomial_local_density_root_counting e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, box_symmetric_with_width X (1 / ((a : ℝ) + 1)) lo hi →
        (count_large_prime_divisors G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def zero_count_bound_all_dimensions : Prop :=
  ∀ n, zero_count_parametric_bound n (recursive_sum_bound n) (recursive_sum_bound_z n)

def zero_count_base_case : Prop :=
  zero_count_parametric_bound 0 (recursive_sum_bound 0) (recursive_sum_bound_z 0)

def zero_count_inductive_step : Prop :=
  ∀ n, zero_count_parametric_bound n (recursive_sum_bound n) (recursive_sum_bound_z n) →
    zero_count_parametric_bound (n + 1) (recursive_sum_bound (n + 1)) (recursive_sum_bound_z (n + 1))

def zero_count_induction_chain : Prop :=
  multi_poly_bezout_resultant → prime_divisor_zero_count_bound_local_density_root_counting → zero_count_inductive_step

def squarefree_factorization_property : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → bounded_multivariate_polynomial_local_density_root_counting e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        content_one_polynomials ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) c ∧ bounded_multivariate_polynomial_local_density_root_counting e (tower_exponential_bound_local_density_root_counting (n + 1) e H) F₁

def squarefree_factorization_from_hypothesis : Prop := degree_bound_factor_local_density_root_counting_3 → squarefree_factorization_property

def bezout_derivative_identity : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → bounded_multivariate_polynomial_local_density_root_counting e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      content_one_polynomials ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      bounded_multivariate_polynomial_local_density_root_counting (augmented_degree_bound e) (product_degree_iterated_bound n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def bezout_derivative_from_hypothesis : Prop := degree_bound_product_local_density_root_counting → bezout_derivative_identity

def height_spectrum_bound_local_density_root_counting (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + C_eval_at_tower C s J

def height_bound_from_constant : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, separable_root_separation_bound C → height_spectrum_bound_local_density_root_counting C

def height_of_algebraic_integer_bound_local_density_root_counting : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ r_plus_A_plus_one r A * log X

def discriminant_bound_from_generator_local_density_root_counting : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ quadratic_r_A_bound r A * log X

open scoped Classical in
def squarefree_divisor_count_bound_local_density_root_counting (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (exponential_C_bound C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ cubic_r_A_a_bound r A a

def main_univariate_consequence : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, valuation_bound_from_discriminant_valuation_height_bounds_5 → irreducible_factor_valuation_existence → height_spectrum_bound_local_density_root_counting C →
    height_of_algebraic_integer_bound_local_density_root_counting → discriminant_bound_from_generator_local_density_root_counting → squarefree_divisor_count_bound_local_density_root_counting C

open scoped Classical in
def squarefree_count_in_interval_local_density_root_counting (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), linear_r_b_bound r b ≤ z → ∀ X : ℝ,
    (composite_exponential_bound C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def interval_squarefree_consequence_local_density_root_counting_3 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, prime_square_divisor_counting → set_covering_inequality →
    squarefree_divisor_count_bound_local_density_root_counting C → squarefree_count_in_interval_local_density_root_counting C

def multivariate_squarefree_density (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    bounded_multivariate_polynomial_local_density_root_counting e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, box_symmetric_with_width X (1 / ((a : ℝ) + 1)) lo hi →
        (count_large_square_divisor F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def multivariate_squarefree_all_dimensions : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, separable_root_separation_bound C →
    ∀ n, multivariate_squarefree_density n (recursive_bound_with_b n) (recursive_bound_with_C C n)

def multivariate_squarefree_base_case : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, multivariate_squarefree_density 0 (recursive_bound_with_b 0) (recursive_bound_with_C C 0)

def multivariate_squarefree_induction_step (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, multivariate_squarefree_density n (recursive_bound_with_b n) (recursive_bound_with_C C n) →
    multivariate_squarefree_density (n + 1) (recursive_bound_with_b (n + 1)) (recursive_bound_with_C C (n + 1))

def multivariate_squarefree_full : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, zero_count_bound_all_dimensions → squarefree_count_in_interval_local_density_root_counting C →
    squarefree_factorization_property → bezout_derivative_identity → multivariate_squarefree_induction_step C

def density_approximation_bound_local_density_root_counting_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, box_symmetric_with_width X η lo hi →
      (count_large_square_divisor F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ product_density_up_to_z F k z - infimum_density F k ∧
      product_density_up_to_z F k z - infimum_density F k ≤ δ

def final_multivariate_consequence_local_density_root_counting_3 : Prop :=
  polynomial_density_exact_formula_local_density_root_counting_3 → periodic_set_counting_bound → density_approximation_bound_local_density_root_counting_2 → multivariate_squarefree_all_dimensions →
    uniform_squarefree_bound

end valuation_height_bounds_4.residue_field_derivations
