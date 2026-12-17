module
public import Proofs.abc_height_properties
public import Proofs.squarefree_gap_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

def bound_coefficient_K_j (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def bound_K_base (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def twin_prime_count_bound (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ def_squarefree n ∧ def_squarefree (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def bounded_gaps_property (B : ℕ) : Prop := ∀ n : ℕ, def_kth_power_free 3 n → def_kth_power_free 3 (n + 2) → n ≤ B

def powerful_number_bounds : Prop :=
  parity_decomposition_and_high_multiplicity → logarithmic_count_of_solutions → radical_properties →
    ∀ j K x : ℕ, abc_inequality (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ def_squarefree n ∧ def_squarefree (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def cube_power_free_base_bounds : Prop :=
  ∀ K : ℕ, generalized_abc_linear (1 / 10) K → bounded_gaps_property ((5 * K) ^ 4)

def computable_nat_functions : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (bound_coefficient_K_j K)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
