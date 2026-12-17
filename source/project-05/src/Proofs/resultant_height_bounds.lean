module
public import Proofs.kfree_integer_counting
public import Proofs.abc_height_properties
public import Proofs.exponential_bound_compositions

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def resultant_height_bound_general (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * valuation_height_bounds_4.homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)

def resultant_height_bound_explicit (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * valuation_height_bounds_4.homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)

def resultant_bound_coeff (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
