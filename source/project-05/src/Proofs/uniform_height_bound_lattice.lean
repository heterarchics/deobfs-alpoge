module
public import Proofs.height_product_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def height_bound_with_discriminant_height_and_lattice_definitions {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + sup_height_over_rows L + Real.log |(discr K : ℝ)|

def normalized_log_sum_height_and_lattice_definitions {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x / w (L (h_infinite_place w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finite_place_sup_norm v x / v (L (main_upper_bound_expression v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def height_inequality_property_height_and_lattice_definitions (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → degree_weight_finsupp y ≤ A * height_bound_with_discriminant_height_and_lattice_definitions L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L < degree_weight_finsupp x →
      ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R),
        pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
        normalized_log_sum_height_and_lattice_definitions L T h_infinite_place main_upper_bound_expression x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * degree_weight_finsupp x +
          (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ))

def exists_height_bound_height_and_lattice_definitions_2 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, height_inequality_property_height_and_lattice_definitions n R d t A
def uniform_height_bound_height_and_lattice_definitions_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → height_inequality_property_height_and_lattice_definitions n R d t (A n R d t)
def computable_height_bound_height_and_lattice_definitions_2 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_height_bound_height_and_lattice_definitions_2 fun n R d t => A (n, R, d, t)

def height_inequality_with_separate_bound (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → degree_weight_finsupp y ≤ B * (1 + sup_height_over_rows L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L < degree_weight_finsupp x →
      ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R),
        pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
        normalized_log_sum_height_and_lattice_definitions L T h_infinite_place main_upper_bound_expression x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * degree_weight_finsupp x +
          (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ))

def exists_separate_height_bound_height_and_lattice_definitions_2 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, height_inequality_with_separate_bound n R d t A (B n)
def uniform_separate_height_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → height_inequality_with_separate_bound n R d t (A n R d t) (B n)
def computable_height_bound_exists_height_and_lattice_definitions_2 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    uniform_separate_height_bound (fun n R d t => A (n, R, d, t)) B

def normalized_place_height (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def no_proper_subsum_zero (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def unit_vector_matrix (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def height_bound_with_place_decomposition (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → no_proper_subsum_zero x →
      (A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) n) < degree_weight_finsupp (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin (n + 1))
        (main_upper_bound_expression : FinitePlace K → Fin n → Fin (n + 1)), pair_nonvanishing_indexed_family (unit_vector_matrix n) T h_infinite_place main_upper_bound_expression →
        normalized_log_sum_height_and_lattice_definitions (unit_vector_matrix n) T h_infinite_place main_upper_bound_expression (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * degree_weight_finsupp (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ))

def height_bound_exists_height_and_lattice_definitions : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, height_bound_with_place_decomposition n d t A
def uniform_height_bound_height_and_lattice_definitions_3 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → height_bound_with_place_decomposition n d t (A n d t)
def computable_uniform_height_bound_exists : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_height_bound_height_and_lattice_definitions_3 fun n d t => A (n, d, t)

def linear_independence_of_columns {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def normalized_place_sum_bound {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finite_place_sup_norm v x * finite_place_sup_norm v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def dual_height_bound_height_and_lattice_definitions (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, linear_independence_of_columns L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → degree_weight_finsupp y ≤ A * height_bound_with_discriminant_height_and_lattice_definitions L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L < degree_weight_finsupp x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * degree_weight_finsupp x ≤ normalized_place_sum_bound L x

def dual_height_bound_exists : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, dual_height_bound_height_and_lattice_definitions n q d t A
def uniform_dual_height_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → dual_height_bound_height_and_lattice_definitions n q d t (A n q d t)
def computable_uniform_dual_bound_exists : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_dual_height_bound fun n q d t => A (n, q, d, t)

def discriminant_height_bound_height_and_lattice_definitions (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → no_proper_subsum_zero x →
      degree_weight_finsupp x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * normalized_place_height x + A * (1 + Real.log |(discr K : ℝ)|)

def discriminant_height_bound_exists : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, discriminant_height_bound_height_and_lattice_definitions n d t A
def computable_bound_family (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → discriminant_height_bound_height_and_lattice_definitions n d t (A n d t)
def exists_computable_bound_height_and_lattice_definitions : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ computable_bound_family fun n d t => A (n, d, t)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
