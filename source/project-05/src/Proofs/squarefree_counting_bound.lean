module
public import Proofs.resultant_growth_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real valuation_height_bounds_4

def approximation_error_bound_local_density_root_counting (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(count_kth_power_divisor_interval f k N L : ℝ) - singular_series_density f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def approximation_bound_from_K : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K →
    approximation_error_bound_local_density_root_counting (aux_with_k_parameter K)

def no_kth_power_root_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      epsilon_bound_local_density_root_counting f.natDegree H k ≤ singular_series_density f k

def existence_large_kth_power_free_value (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ k_th_power_free k (f.eval m)

def kth_power_free_from_K : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K →
    existence_large_kth_power_free_value (specialized_bound_at_zero K)

open scoped Classical in
def squarefree_counting_bound_local_density_root_counting_3 (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def squarefree_counting_from_K : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K →
    squarefree_counting_bound_local_density_root_counting_3 (unit_dimension_bound K)

def squarefree_in_interval_from_bound (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def squarefree_from_K_bound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K →
    squarefree_in_interval_from_bound (fun a => unit_dimension_bound K a 1)

def computability_of_derived_functions : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        aux_with_k_parameter K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => specialized_bound_at_zero K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => unit_dimension_bound K x.1 x.2)

def bezout_bound_for_separable_polynomial : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (bound_base_d_H f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def auxiliary_polynomial_degree_and_coefficient_bound : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (shifted_composition_product f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((shifted_composition_product f J l).coeff i : ℝ)| ≤
        bound_d_H_J_l f.natDegree H J l

def separability_preserved_by_auxiliary_construction : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((shifted_composition_product f J (H_shift H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def square_divisor_count_bound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * H_shift H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * H_shift H : ℕ))} ≤
          aux_bound_with_exponential K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def main_implication_chain_one_local_density_root_counting_2 : Prop :=
  auxiliary_polynomial_degree_and_coefficient_bound → separability_preserved_by_auxiliary_construction → square_divisor_count_bound

def euler_product_approximation : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, bound_base_d_H f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - singular_series_density f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - singular_series_density f k ≤
          (f.natDegree : ℝ) / z

def main_implication_chain_two_local_density_root_counting : Prop := bezout_bound_for_separable_polynomial → root_count_bound_from_bezout → euler_product_approximation

open scoped Classical in
def coprime_count_error_bound : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def large_square_divisor_count_bound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, aux_power_sum_bound K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ bound_shifted_d_H_b f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def main_implication_chain_three_local_density_root_counting_3 : Prop :=
  bezout_bound_for_separable_polynomial → prime_square_divisor_counting → set_covering_inequality → square_divisor_count_bound →
    large_square_divisor_count_bound

def main_implication_chain_four_local_density_root_counting : Prop :=
  euler_product_approximation → coprime_count_error_bound → large_square_divisor_count_bound → approximation_bound_from_K

def main_implication_chain_five_local_density_root_counting_3 : Prop :=
  bezout_bound_for_separable_polynomial → root_count_bound_from_bezout → no_kth_power_root_bound

def main_implication_chain_six_local_density_root_counting_3 : Prop :=
  approximation_bound_from_K → no_kth_power_root_bound → kth_power_free_from_K

def implication_approximation_to_squarefree_counting : Prop :=
  approximation_bound_from_K → singular_series_density_at_two_equals_six_over_pi_squared_local_density_root_counting → squarefree_counting_from_K

def implication_squarefree_counting_to_squarefree_bound : Prop :=
  squarefree_counting_from_K → squarefree_from_K_bound

end valuation_height_bounds_4.residue_field_derivations
