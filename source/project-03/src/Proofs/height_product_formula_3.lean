module
public import Proofs.uniform_height_bound_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def product_formula_conjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T h_infinite_place main_upper_bound_expression x ∧
        Real.log (lhs L T h_infinite_place main_upper_bound_expression x) = -((Module.finrank ℚ K : ℝ) * normalized_log_sum_height_and_lattice_definitions L T h_infinite_place main_upper_bound_expression x)

def height_positivity_statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < height_product_height_and_lattice_definitions x

def some_nonnegativity_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ sup_height_over_rows L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (product_abs_norms_finite_places T) ∧ ∀ r, degree_weight_finsupp (L r) ≤ sup_height_over_rows L

def sum_zero_vector_height_bound_height_and_lattice_definitions_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    no_proper_subsum_zero x → ∃ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin (n + 1))
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin (n + 1)), pair_nonvanishing_indexed_family (unit_vector_matrix n) T h_infinite_place main_upper_bound_expression ∧
      Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) = normalized_place_height x ∧
      ((n : ℝ) + 1) * degree_weight_finsupp x - n * Real.log n ≤ normalized_log_sum_height_and_lattice_definitions (unit_vector_matrix n) T h_infinite_place main_upper_bound_expression (fun j : Fin n => x j.succ)

def height_drop_coordinate_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    no_proper_subsum_zero x →
      degree_weight_finsupp (fun j : Fin n => x j.succ) ≤ degree_weight_finsupp x ∧ degree_weight_finsupp x ≤ degree_weight_finsupp (fun j : Fin n => x j.succ) + Real.log n

def discriminant_log_identity_statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def max_bound_A (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def bound_A_shifted (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
