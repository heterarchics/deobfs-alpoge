module
public import Proofs.resultant_height_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def coefficient_logarithmic_bounds : Prop :=
  ∀ T : ℕ → ℕ → ℕ, height_lower_bound_property_def T → ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * valuation_height_bounds_4.homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
          (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)

def real_value_lower_bounds : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ 1 → ∀ (n : ℕ) (a b : ℤ), b * valuation_height_bounds_4.homogenized_polynomial_value f a b ≠ 0 →
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
      (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ)

def exponential_to_power_bound : Prop :=
  ∀ d H A n : ℕ, Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ)

def exponential_to_base_bound : Prop :=
  ∀ q H A n : ℕ, 2 ≤ H → Real.exp (((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)) ≤ (H : ℝ) ^ (3 * q * A)

def T_function_reduction_proposition : Prop := ∀ T : ℕ → ℕ → ℕ, height_lower_bound_property_def T → resultant_height_bound_general (exponential_bound_base_equal_sums_powers_main T)

def prop_double_sequence_implication : Prop := ∀ T : ℕ → ℕ → ℕ, height_lower_bound_property_def T → resultant_height_bound_explicit (resultant_bound_coeff T)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
