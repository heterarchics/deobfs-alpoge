module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infinite_place_sup_norm_height_and_lattice_definitions (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finite_place_sup_norm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def height_product_height_and_lattice_definitions (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_sup_norm v x

def weighted_sum_sieve_parameters_and_approximation (x : Fin n → K) : ℝ := Real.log (height_product_height_and_lattice_definitions x) / (Module.finrank ℚ K : ℝ)

def height_with_unity_prepended (l : Fin n → K) : ℝ := weighted_sum_sieve_parameters_and_approximation (Fin.cons 1 l : Fin (n + 1) → K)

def sup_height_over_rows {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, height_with_unity_prepended (L r)

def product_abs_norms_finite_places (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def place_product_bound {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + sup_height_over_rows L + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (h_infinite_place w i) ⬝ᵥ x) / infinite_place_sup_norm_height_and_lattice_definitions w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (main_upper_bound_expression v i) ⬝ᵥ x) / finite_place_sup_norm v x

def pair_nonvanishing_indexed_family {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (h_infinite_place w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (main_upper_bound_expression v i)

def orthogonal_lattice_existence (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_infinite_place main_upper_bound_expression x ≤ height_product_height_and_lattice_definitions x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * place_product_bound L T < weighted_sum_sieve_parameters_and_approximation x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ weighted_sum_sieve_parameters_and_approximation y ≤ A * place_product_bound L T

def orthogonal_existence_with_constant_height_and_lattice_definitions_2 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, orthogonal_lattice_existence n R d t A

def orthogonal_constant_function (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → orthogonal_lattice_existence n R d t (A n R d t)

def computable_orthogonal_constant : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ orthogonal_constant_function fun n R d t => A (n, R, d, t)

def orthogonal_lattice_simplified_bound (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_infinite_place main_upper_bound_expression x ≤ height_product_height_and_lattice_definitions x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * place_product_bound L T < weighted_sum_sieve_parameters_and_approximation x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ weighted_sum_sieve_parameters_and_approximation y ≤ B * (1 + sup_height_over_rows L)

def simplified_orthogonal_existence_height_and_lattice_definitions_2 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, orthogonal_lattice_simplified_bound n R d t A (B n)

def simplified_orthogonal_constant_pair (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → orthogonal_lattice_simplified_bound n R d t (A n R d t) (B n)

def computable_simplified_orthogonal_constants : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    simplified_orthogonal_constant_pair (fun n R d t => A (n, R, d, t)) B

def sup_norm_integer_vector (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def simplified_place_product_bound {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + sup_height_over_rows L + Real.log |(discr F : ℝ)|

def integer_orthogonal_existence (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ sup_norm_integer_vector x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * simplified_place_product_bound L < Real.log (sup_norm_integer_vector x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (sup_norm_integer_vector y) ≤ A * simplified_place_product_bound L

def integer_orthogonal_existence_with_constant_height_and_lattice_definitions_2 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, integer_orthogonal_existence n R d t A

def integer_orthogonal_constant_function (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → integer_orthogonal_existence n R d t (A n R d t)

def computable_function_exists : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ integer_orthogonal_constant_function fun n R d t => A (n, R, d, t)

end bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions
