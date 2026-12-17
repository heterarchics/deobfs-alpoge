module
public import Proofs.height_product_formula_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def nonneg_normalized_place_sum_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ normalized_place_sum_bound L x

def nonvanishing_rows_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → linear_independence_of_columns L →
    ∀ j, L j ≠ 0

def main_inequality_property_height_and_lattice_definitions (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → linear_independence_of_columns L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin q) (main_upper_bound_expression : FinitePlace K → Fin n → Fin q),
      pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression ∧
      (q : ℝ) * degree_weight_finsupp x ≤ normalized_log_sum_height_and_lattice_definitions L T h_infinite_place main_upper_bound_expression x + normalized_place_sum_bound L x -
        (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ)) + C n q * height_bound_with_discriminant_height_and_lattice_definitions L

def combined_bound_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
