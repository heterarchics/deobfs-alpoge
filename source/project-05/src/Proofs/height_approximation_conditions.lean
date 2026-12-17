module
public import Proofs.kfree_integer_counting

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def height_bound_condition_computable_height_bound_parameters (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    separable_poly_log_height_bound (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (count_small_prime_square_divisors f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def approximation_error_bound_condition (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X : ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
