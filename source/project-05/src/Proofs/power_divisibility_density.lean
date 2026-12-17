module
public import Proofs.power_free_density

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real Filter Topology

def separable_polynomial_power_divisibility : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    short_interval_asymptotic_density f k

def implies_polynomial_value_lower_bound_to_power_divisibility : Prop := polynomial_value_lower_bound → separable_polynomial_power_divisibility

def power_divisibility_iff_no_prime_power_root_local_density_root_counting : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < singular_series_density f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def infinite_non_divisible_values : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | k_th_power_free k (f.eval m)}.Infinite

def implication_a_to_b_local_density_root_counting : Prop := polynomial_value_lower_bound → infinite_non_divisible_values

open scoped Classical in
def squarefree_counting_asymptotic_local_density_root_counting : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def implication_a_to_squarefree_counting : Prop := polynomial_value_lower_bound → squarefree_counting_asymptotic_local_density_root_counting

def squarefree_polynomial_property : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → box_asymptotic_density_multivar F k

def implication_b_to_squarefree_polynomial : Prop := sublinear_error_vojta_conjecture → squarefree_polynomial_property

def polynomial_density_convergence : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => product_density_up_to_z F k z) atTop (𝓝 (infimum_density F k))

def polynomial_density_exact_formula_local_density_root_counting_3 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * product_density_up_to_z F k z

open scoped Classical in
def periodic_set_counting_bound : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def squarefree_implies_property : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → box_upper_density_bound_multivar F → box_asymptotic_density_multivar F k

def chain_to_squarefree_polynomial : Prop :=
  polynomial_density_convergence → polynomial_density_exact_formula_local_density_root_counting_3 → periodic_set_counting_bound → squarefree_implies_property

def bezout_separable_polynomial_local_density_root_counting : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def root_count_bound_from_bezout : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      count_divisibility_mod_p_k f (p ^ k) ≤ f.natDegree

open scoped Classical in
def prime_square_divisor_counting : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def implication_root_bound_to_counting : Prop := root_count_bound_from_bezout → prime_square_divisor_counting

def set_covering_inequality : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def separable_polynomial_root_growth_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def implies_polynomial_value_lower_bound_to_root_growth : Prop := polynomial_value_lower_bound → separable_polynomial_root_growth_bound

def separable_polynomial_large_prime_square_divisor_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → large_prime_square_divisor_upper_bound f

def conjunction_implies_separable_polynomial_property : Prop :=
  bezout_separable_polynomial_local_density_root_counting → prime_square_divisor_counting → set_covering_inequality → separable_polynomial_root_growth_bound → separable_polynomial_large_prime_square_divisor_bound

def polynomial_degree_bound_property : Prop :=
  ∀ f : ℤ[X], (large_prime_square_divisor_upper_bound f → box_upper_density_bound_multivar (univariate_to_multivariate_embedding_local_density_root_counting f)) ∧
    ∀ k : ℕ, 1 ≤ k → box_asymptotic_density_multivar (univariate_to_multivariate_embedding_local_density_root_counting f) k → short_interval_asymptotic_density f k

def bezout_and_root_count_implies_power_divisibility_iff : Prop :=
  bezout_separable_polynomial_local_density_root_counting → root_count_bound_from_bezout → power_divisibility_iff_no_prime_power_root_local_density_root_counting

def singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting : Prop := singular_series_density X 2 = 6 / π ^ 2

def conjunction_implies_separable_polynomial_power_divisibility : Prop :=
  squarefree_implies_property → polynomial_degree_bound_property → separable_polynomial_large_prime_square_divisor_bound → separable_polynomial_power_divisibility

def implies_infinite_non_divisible_values : Prop :=
  separable_polynomial_power_divisibility → power_divisibility_iff_no_prime_power_root_local_density_root_counting → infinite_non_divisible_values

def implies_squarefree_counting_asymptotic : Prop :=
  separable_polynomial_power_divisibility → singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting → squarefree_counting_asymptotic_local_density_root_counting

end valuation_height_bounds_4.residue_field_derivations
