module
public import Proofs.abc_height_properties
public import Proofs.power_sum_injectivity

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

def threshold_bound_formula_equal_sums_powers_main (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def unique_sum_of_powers_equal_sums_powers_main (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def fermat_coprime_reduction_equal_sums_powers_main_3 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def radical_and_fermat_bounds : Prop :=
  ∀ K : ℕ → ℕ, abc_approximation_property_def K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def common_factor_decomposition : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def four_integer_vector_property : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    no_proper_subsum_zero ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def prime_divides_power : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def no_large_n_under_conditions : Prop :=
  ∀ κ C : ℕ, bounded_coefficient_property_valuation_height_bounds_5 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    no_proper_subsum_zero ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def fermat_type_no_solution : Prop :=
  fermat_coprime_reduction_equal_sums_powers_main_3 → radical_and_fermat_bounds → common_factor_decomposition → four_integer_vector_property →
    prime_divides_power → no_large_n_under_conditions →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), abc_approximation_property_def K → bounded_coefficient_property_valuation_height_bounds_5 4 κ C →
      unique_sum_of_powers_equal_sums_powers_main (threshold_bound_formula_equal_sums_powers_main (K 0) κ C)

def computable_triple_predicate_is_computable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => threshold_bound_formula_equal_sums_powers_main p.1 p.2.1 p.2.2

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
