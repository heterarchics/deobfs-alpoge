module
public import Proofs.vojta_inequality_conjecture

@[expose] public section

noncomputable section

open scoped Classical

namespace valuation_height_bounds_4.squarefree_value_density

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds Filter Topology

def no_prime_power_divisor (k : ℕ) (v : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ k ∣ v)

def count_roots_mod_q (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card

def local_density_factor_valuation_height_bounds_5 (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (count_roots_mod_q f (p ^ k) : ℝ) / ((p : ℝ) ^ k)

def product_density_primes_upto_z (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, local_density_factor_valuation_height_bounds_5 f k p

def singular_series_univariate (f : ℤ[X]) (k : ℕ) : ℝ := ⨅ z : ℕ, product_density_primes_upto_z f k z

def count_kth_powers_interval (f : ℤ[X]) (k : ℕ) (X h : ℝ) : ℕ :=
  ((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ => no_prime_power_divisor k (f.eval m)).card

def box_integer_points {n : ℕ} (a b : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (a i) (b i)

def box_symmetric_with_width {n : ℕ} (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i + 1 : ℤ) : ℝ)

def residue_box (n q : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

def count_roots_mod_n {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  ((residue_box n q).filter fun x => (q : ℤ) ∣ MvPolynomial.eval x F).card

def density_nonzero_mod_p_k_multivariate {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (count_roots_mod_n F (p ^ k) : ℝ) / ((p : ℝ) ^ k) ^ n

def product_density_primes_upto_z_multivariate {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, density_nonzero_mod_p_k_multivariate F k p

def singular_series_multivariate {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ := ⨅ z : ℕ, product_density_primes_upto_z_multivariate F k z

def count_kth_powers_box {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  ((box_integer_points a b).filter fun x => no_prime_power_divisor k (MvPolynomial.eval x F)).card

def conjecture_univariate_kth_powers : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(count_kth_powers_interval f k X h : ℝ) - singular_series_univariate f k * h| ≤ δ * h

def main_implication_squarefree_value_density_2 : Prop := three_ideal_height_bound → conjecture_univariate_kth_powers

def singular_series_positivity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < singular_series_univariate f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m))

def infinitely_many_kfree_values_univariate : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ ((p : ℤ) ^ k ∣ f.eval m)) → {m : ℤ | no_prime_power_divisor k (f.eval m)}.Infinite

def abc_implies_infinitely_many_kfree_values_univariate : Prop := three_ideal_height_bound → infinitely_many_kfree_values_univariate

def squarefree_counting_asymptotic_local_density_root_counting : Prop :=
  ∀ η > (0 : ℝ), η ≤ 1 → ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    |(((Finset.Ioc ⌊X⌋ ⌊X + X ^ η⌋).filter fun m : ℤ => Squarefree m).card : ℝ) - 6 / π ^ 2 * X ^ η|
      ≤ δ * X ^ η

def implication_a_to_squarefree_counting : Prop := three_ideal_height_bound → squarefree_counting_asymptotic_local_density_root_counting

def squarefree_in_short_interval_existence : Prop :=
  ∀ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ m : ℤ, X < m ∧ (m : ℝ) ≤ X + X ^ η ∧ Squarefree m

def abc_implies_squarefree_in_short_interval_existence : Prop := three_ideal_height_bound → squarefree_in_short_interval_existence

def multivariate_kfree_density_convergence : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ k : ℕ, 2 ≤ k → ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ,
      box_symmetric_with_width X η a b →
        |(count_kth_powers_box F k a b : ℝ) - singular_series_multivariate F k * (box_integer_points a b).card| ≤ δ * (box_integer_points a b).card

def hypothesis_implies_multivariate_kfree_density : Prop := sublinear_error_vojta_conjecture → multivariate_kfree_density_convergence

def few_large_prime_squares_multivariate {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, box_symmetric_with_width X η a b →
    (((box_integer_points a b).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F).card : ℝ)
      ≤ δ * (box_integer_points a b).card

def few_large_prime_squares_univariate (f : ℤ[X]) (η : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
    (((Finset.Ioc ⌊X⌋ ⌊X + h⌋).filter fun m : ℤ =>
        ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * h

def product_prime_powers_upto_z (k z : ℕ) : ℕ := ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, p ^ k

def periodic_set_counting_bound : Prop :=
  ∀ (n Q : ℕ), 0 < Q → ∀ P : (Fin n → ℤ) → Prop,
    (∀ x y : Fin n → ℤ, (∀ i, (Q : ℤ) ∣ x i - y i) → (P x ↔ P y)) →
      ∀ δ > (0 : ℝ), ∃ L : ℤ, ∀ a b : Fin n → ℤ, (∀ i, L ≤ b i - a i + 1) →
        |(((box_integer_points a b).filter P).card : ℝ)
            - (((residue_box n Q).filter P).card : ℝ) / (Q : ℝ) ^ n * (box_integer_points a b).card|
          ≤ δ * (box_integer_points a b).card

def local_density_modulus_formula : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    (((residue_box n (product_prime_powers_upto_z k z)).filter fun x =>
        ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval x F)).card : ℝ)
      / (product_prime_powers_upto_z k z : ℝ) ^ n = product_density_primes_upto_z_multivariate F k z

def local_density_converges_multivariate : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => product_density_primes_upto_z_multivariate F k z) atTop (𝓝 (singular_series_multivariate F k))

def local_density_converges_univariate : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), Tendsto (fun z => product_density_primes_upto_z f k z) atTop (𝓝 (singular_series_univariate f k))

def few_large_squares_implies_multivariate_kfree_density : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), few_large_prime_squares_multivariate F η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, box_symmetric_with_width X η a b →
      |(count_kth_powers_box F k a b : ℝ) - singular_series_multivariate F k * (box_integer_points a b).card| ≤ δ * (box_integer_points a b).card

def main_hypothesis_chain_multivariate : Prop :=
  periodic_set_counting_bound → local_density_modulus_formula → local_density_converges_multivariate → few_large_squares_implies_multivariate_kfree_density

def asymptotic_density_approximation_univariate : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), 2 ≤ k → ∀ η > (0 : ℝ), few_large_prime_squares_univariate f η →
    ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ η ≤ h → h ≤ X →
      |(count_kth_powers_interval f k X h : ℝ) - singular_series_univariate f k * h| ≤ δ * h

def main_hypothesis_chain_univariate : Prop :=
  periodic_set_counting_bound → local_density_modulus_formula → local_density_converges_univariate → asymptotic_density_approximation_univariate

def bezout_identity_for_separable_polynomials : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def root_count_bound_from_bezout : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k → u * f + v * derivative f = Polynomial.C D →
    ¬ ((p : ℤ) ∣ D) → count_roots_mod_q f (p ^ k) ≤ f.natDegree

def prime_square_divisor_counting : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D → ∀ (A : ℤ) (H z : ℕ), 1 ≤ z →
    (((Finset.Ioc A (A + H)).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℝ) ≤ (H : ℝ) / z ∧
        ¬ ((p : ℤ) ∣ D) ∧ (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ 2 * f.natDegree * H / z

def implication_root_bound_to_counting : Prop := root_count_bound_from_bezout → prime_square_divisor_counting

def arithmetic_progression_counting_bound_squarefree_value_density_2 : Prop :=
  ∀ (S : Finset ℤ) (A : ℤ) (H l J j : ℕ), 0 < J → S ⊆ Finset.Ioc A (A + H) →
    (∀ m : ℤ, A - (J : ℤ) * l < m → m ≤ A + H →
      ((Finset.range J).filter fun i => m + (i : ℤ) * l ∈ S).card ≤ j) →
        (S.card : ℝ) * J ≤ j * ((H : ℝ) + J * l)

def shifted_composition_separability : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ,
    ((∏ i ∈ Finset.range J, f.comp (Polynomial.X + Polynomial.C ((i : ℤ) * l))).map
      (Int.castRingHom ℚ)).Separable

def large_prime_square_divisor_count : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), ∃ j₀ : ℕ, ∃ l : ℕ, 0 < l ∧
    ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℤ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ) * l)).card ≤ j₀

def main_hypothesis_chain_large_prime_squares : Prop := shifted_composition_separability → three_ideal_height_bound → large_prime_square_divisor_count

def polynomial_separable_few_large_prime_squares : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ η > (0 : ℝ), few_large_prime_squares_univariate f η

def main_implication_chain_four_to_polynomial_condition : Prop :=
  bezout_identity_for_separable_polynomials → prime_square_divisor_counting → arithmetic_progression_counting_bound_squarefree_value_density_2 → large_prime_square_divisor_count → polynomial_separable_few_large_prime_squares

def main_implication_chain_five_to_singular_series : Prop :=
  bezout_identity_for_separable_polynomials → root_count_bound_from_bezout → local_density_converges_univariate → singular_series_positivity

def singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting : Prop := singular_series_univariate Polynomial.X 2 = 6 / π ^ 2

def no_prime_square_divisor_iff_squarefree : Prop := ∀ v : ℤ, no_prime_power_divisor 2 v ↔ Squarefree v

def main_implication_chain_six_to_kfree_values : Prop :=
  conjecture_univariate_kth_powers → singular_series_positivity → infinitely_many_kfree_values_univariate

def counting_implication_chain : Prop :=
  conjecture_univariate_kth_powers → singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting → no_prime_square_divisor_iff_squarefree → squarefree_counting_asymptotic_local_density_root_counting

def implies_squarefree_value_density_2 : Prop :=
  squarefree_counting_asymptotic_local_density_root_counting → squarefree_in_short_interval_existence

def prime_divisor_zero_count_bound_squarefree_value_density_2 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), ∃ c : ℝ, ∀ p : ℕ, p.Prime → (∃ s, ¬ ((p : ℤ) ∣ R.coeff s)) →
    ∀ a b : Fin n → ℤ, (∀ i, (p : ℤ) ≤ b i - a i + 1) →
      (((box_integer_points a b).filter fun x => (p : ℤ) ∣ MvPolynomial.eval x R).card : ℝ)
        ≤ c * (box_integer_points a b).card / p

def nonzero_poly_zero_count_bound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ c : ℝ, ∀ L : ℤ, 0 < L → ∀ a b : Fin n → ℤ,
    (∀ i, L ≤ b i - a i + 1) →
      (((box_integer_points a b).filter fun x => MvPolynomial.eval x R = 0).card : ℝ) ≤ c * (box_integer_points a b).card / L

def coprime_polynomial_family {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ d : MvPolynomial (Fin n) ℚ, (∀ i, d ∣ MvPolynomial.map (Int.castRingHom ℚ) (G i)) → IsUnit d

def common_zero_density_bound (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), coprime_polynomial_family G → ∀ η > (0 : ℝ), ∃ c : ℝ,
    ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ a b : Fin n → ℤ, box_symmetric_with_width X η a b →
      (((box_integer_points a b).filter fun x =>
          ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)).card : ℝ)
        ≤ c * (box_integer_points a b).card / z

def common_zero_bound_all_dims : Prop := ∀ n, common_zero_density_bound n

def common_zero_bound_dim_zero : Prop := common_zero_density_bound 0

def coprime_family_has_nontrivial_combination : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), coprime_polynomial_family G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
      ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

def content_coprimality_in_n_variables : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), coprime_polynomial_family G →
    ∀ d : MvPolynomial (Fin n) ℚ,
      (∀ i j, d ∣ MvPolynomial.map (Int.castRingHom ℚ) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) →
        IsUnit d

def density_bound_induction_step : Prop := ∀ n, common_zero_density_bound n → common_zero_density_bound (n + 1)

def induction_step_hypotheses : Prop :=
  prime_divisor_zero_count_bound_squarefree_value_density_2 → nonzero_poly_zero_count_bound → coprime_family_has_nontrivial_combination → content_coprimality_in_n_variables → density_bound_induction_step

def height_bound_from_minimal_polynomial : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → aeval α f = 0 →
    ht α ≤ log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|)

def discriminant_height_bound_squarefree_value_density_2 : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (α : K), f ≠ 0 → f.natDegree ≤ r →
    aeval α f = 0 → IntermediateField.adjoin ℚ {α} = ⊤ →
      log |(discr K : ℝ)| ≤ c * (1 + log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|))

def valuation_bound_from_bezout : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f u v φ : ℤ[X]) (D : ℤ) (α : K) (m : ℤ) (p : ℕ), p.Prime →
    u * f + v * derivative f = Polynomial.C D → ¬ ((p : ℤ) ∣ D) → φ ∣ f →
      Irreducible (φ.map (Int.castRingHom ℚ)) → aeval α φ = 0 → (p : ℤ) ∣ φ.eval m → (p : ℤ) ^ 2 ∣ f.eval m →
        ∃ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (p : K) < 1 ∧ w.valuation K (α - m) ≤ w.valuation K (p : K) ^ 2

def product_polynomial_valuation_inequality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K) (J : ℕ), (∀ i : ℕ, i < J → x ≠ (i : K)) →
    ∀ (I : Finset ℕ) (w : ℕ → HeightOneSpectrum (𝓞 K)) (y : ℕ → K), I ⊆ Finset.range J →
      (∀ i ∈ I, (w i).valuation K (y i) < 1 ∧ (w i).valuation K (x - i) ≤ (w i).valuation K (y i) ^ 2) →
        defect_sum (∏ i ∈ Finset.range J, (Polynomial.X - Polynomial.C (i : ℚ))) x
          ≤ ((J : ℝ) + 1) * ht x + J * log (2 * J)
            - (∑ i ∈ I, log (Ideal.absNorm (w i).asIdeal)) / finrank ℚ K

def bounded_count_of_large_square_divisors : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), 1 ≤ f.natDegree → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ m : ℤ, |(m : ℝ)| ≤ 2 * X →
        (∀ i : ℕ, i < J → f.eval (m + i) ≠ 0) →
          ((Finset.range J).filter fun i => ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + i)).card ≤ j₀

def univariate_squarefree_chain : Prop :=
  sublinear_error_vojta_conjecture → height_bound_from_minimal_polynomial → discriminant_height_bound_squarefree_value_density_2 → valuation_bound_from_bezout → product_polynomial_valuation_inequality → bounded_count_of_large_square_divisors

def density_bound_of_large_square_divisors : Prop :=
  ∀ (r : ℕ) (a η : ℝ), 0 < η → ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (f u v : ℤ[X]) (D : ℤ), f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ a) →
      u * f + v * derivative f = Polynomial.C D → D ≠ 0 → ∀ A B : ℤ, -X ≤ (A : ℝ) → (B : ℝ) ≤ X →
        X ^ η ≤ ((B - A + 1 : ℤ) : ℝ) →
          (((Finset.Icc A B).filter fun m : ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ ((p : ℤ) ∣ D) ∧
            (p : ℤ) ^ 2 ∣ f.eval m).card : ℝ) ≤ δ * ((B - A + 1 : ℤ) : ℝ)

def univariate_density_chain : Prop := prime_square_divisor_counting → arithmetic_progression_counting_bound_squarefree_value_density_2 → bounded_count_of_large_square_divisors → density_bound_of_large_square_divisors

def multivariate_bezout_decomposition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ (u v : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      u * MvPolynomial.finSuccEquiv ℤ n F + v * derivative (MvPolynomial.finSuccEquiv ℤ n F) = Polynomial.C D

def primitive_squarefree_implies_property : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    (MvPolynomial.finSuccEquiv ℤ n F).IsPrimitive → ∀ η > (0 : ℝ), few_large_prime_squares_multivariate F η

def multivariate_main_chain : Prop := multivariate_bezout_decomposition → density_bound_of_large_square_divisors → common_zero_bound_all_dims → nonzero_poly_zero_count_bound → primitive_squarefree_implies_property

def induction_step_on_variable_count : Prop :=
  ∀ n : ℕ, (∀ G : MvPolynomial (Fin n) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) →
      ∀ η > (0 : ℝ), few_large_prime_squares_multivariate G η) →
    ∀ F : MvPolynomial (Fin (n + 1)) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
      ∀ η > (0 : ℝ), few_large_prime_squares_multivariate F η

def induction_assembly : Prop := primitive_squarefree_implies_property → common_zero_bound_all_dims → induction_step_on_variable_count

def base_case_zero_variables : Prop :=
  ∀ F : MvPolynomial (Fin 0) ℤ, Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), few_large_prime_squares_multivariate F η

def all_squarefree_multivariate_property : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ η > (0 : ℝ), few_large_prime_squares_multivariate F η

theorem derive_squarefree_value_density_2_2 (h₀ : common_zero_bound_dim_zero) (hs : density_bound_induction_step) : common_zero_bound_all_dims := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem derive_all_squarefree_by_induction (h₀ : base_case_zero_variables) (hs : induction_step_on_variable_count) : all_squarefree_multivariate_property := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih => exact hs n ih

theorem derive_squarefree_value_density_2_3 (hs : asymptotic_density_approximation_univariate) (ht : polynomial_separable_few_large_prime_squares) :
    conjecture_univariate_kth_powers :=
  fun f hf k hk η hη => hs f k hk η hη (ht f hf η hη)

theorem derive_squarefree_value_density_2_4 (hs : few_large_squares_implies_multivariate_kfree_density) (ht : all_squarefree_multivariate_property) : multivariate_kfree_density_convergence :=
  fun n F hF k hk η hη => hs n F k hk η hη (ht n F hF η hη)

theorem derive_squarefree_value_density_2_5 (hS : asymptotic_density_approximation_univariate) (hB : bezout_identity_for_separable_polynomials)
    (hM : prime_square_divisor_counting) (hD : arithmetic_progression_counting_bound_squarefree_value_density_2) (hP : shifted_composition_separability) (hT : main_implication_chain_four_to_polynomial_condition)
    (hL : main_hypothesis_chain_large_prime_squares) : main_implication_squarefree_value_density_2 :=
  fun hR => derive_squarefree_value_density_2_3 hS (hT hB hM hD (hL hP hR))

theorem main_result_24 (hS : few_large_squares_implies_multivariate_kfree_density) (hM : prime_square_divisor_counting) (hD : arithmetic_progression_counting_bound_squarefree_value_density_2)
    (hH : height_bound_from_minimal_polynomial) (hC : discriminant_height_bound_squarefree_value_density_2) (hQ : valuation_bound_from_bezout) (hU : product_polynomial_valuation_inequality)
    (hL : univariate_squarefree_chain) (hF : univariate_density_chain) (hB : multivariate_bezout_decomposition) (hE : common_zero_bound_all_dims) (morphism_evaluation_at_points : nonzero_poly_zero_count_bound)
    (hP : multivariate_main_chain) (h₀ : base_case_zero_variables) (hI : induction_assembly) : hypothesis_implies_multivariate_kfree_density :=
  fun hR => derive_squarefree_value_density_2_4 hS
    (derive_all_squarefree_by_induction h₀ (hI (hP hB (hF hM hD (hL hR hH hC hQ hU)) hE morphism_evaluation_at_points) hE))

theorem lemma_1 (hK : main_implication_squarefree_value_density_2) (hI : main_implication_chain_six_to_kfree_values)
    (hP : singular_series_positivity) : abc_implies_infinitely_many_kfree_values_univariate :=
  fun hR => hI (hK hR) hP

theorem main_implication_chain_lemma_2 (hK : main_implication_squarefree_value_density_2) (hF : counting_implication_chain)
    (hV : singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting) (hT : no_prime_square_divisor_iff_squarefree) : implication_a_to_squarefree_counting :=
  fun hR => hF (hK hR) hV hT

theorem main_implication_chain_lemma_3 (hS : implication_a_to_squarefree_counting)
    (hF : implies_squarefree_value_density_2) : abc_implies_squarefree_in_short_interval_existence :=
  fun hR => hF (hS hR)

end valuation_height_bounds_4.squarefree_value_density
