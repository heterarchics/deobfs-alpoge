module
public import Proofs.squarefree_number_gaps
public import Proofs.vojta_height_conjectures

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def product_growth_bound_squarefree_gap_density : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (high_multiplicity_part_2 m : ℝ)) ≤ C * (n : ℝ) ^ (2 + ε)

def high_multiplicity_part : Prop :=
  ∀ m : ℕ, 0 < m → high_multiplicity_part_2 m * radical_diophantine_approximation_height_bounds m ^ 2 ≤ m ^ 2

def fibonacci_basic_properties : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ), radical_diophantine_approximation_height_bounds (∏ i ∈ s, f i) ≤ ∏ i ∈ s, radical_diophantine_approximation_height_bounds (f i)

def product_lower_bound_conjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ radical_diophantine_approximation_height_bounds (∏ m ∈ Finset.Ioc n (n + k), m)

def product_bound_implies_lower_bound : Prop := polynomial_value_lower_bound → product_lower_bound_conjecture

def conjecture_chain_to : Prop :=
  high_multiplicity_part → fibonacci_basic_properties → product_lower_bound_conjecture → product_growth_bound_squarefree_gap_density

end bounded_height_framework.squarefree_gap_density
