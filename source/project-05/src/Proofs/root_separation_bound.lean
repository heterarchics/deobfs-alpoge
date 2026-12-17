module
public import Proofs.abc_height_properties
public import Proofs.exponential_bound_compositions
public import Proofs.squarefree_gap_density_6
public import Proofs.separable_radical_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial bounded_height_framework.squarefree_gap_density

def root_separation_bound_property (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (radical_diophantine_approximation_height_bounds (f.eval m).natAbs : ℝ)

def root_bound_implies_separation : Prop := ∀ T : ℕ → ℕ → ℕ, height_lower_bound_property_def T → root_separation_bound_property (exponential_bound_base_equal_sums_powers_main T)

def polynomial_coefficient_bounds : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def rising_factorial_polynomial : Prop :=
  polynomial_coefficient_bounds → ∀ R : ℕ → ℕ → ℕ → ℕ, root_separation_bound_property R →
    binomial_product_bound (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def product_upper_bound_property (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (high_multiplicity_part_2 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def product_bound_from_root_bound : Prop :=
  high_multiplicity_part → fibonacci_basic_properties → ∀ c : ℕ → ℕ → ℕ, binomial_product_bound c →
    product_upper_bound_property (quadratic_coefficient_bound_equal_sums_powers_main c)

def abs_pow_bound : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def separable_bunyakovsky_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (product_over_prime_subset S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def real_pow_decomposition : Prop :=
  radical_prime_factorization → abs_pow_bound → ∀ R : ℕ → ℕ → ℕ → ℕ, root_separation_bound_property R →
    separable_bunyakovsky_bound (scaled_linear_bound_equal_sums_powers_main R)

def computable_nat_functions_2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => exponential_bound_base_equal_sums_powers_main T x.1 x.2.1 x.2.2) ∧
      Computable₂ (factorial_shifted_bound T) ∧ Computable₂ (composed_quadratic_bound T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composed_scaled_bound T x.1 x.2.1 x.2.2)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
