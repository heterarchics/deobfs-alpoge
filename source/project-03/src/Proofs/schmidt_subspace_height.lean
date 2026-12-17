module
public import Proofs.schwarz_lemma_bounds
public import Proofs.height_bound_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def weighted_polynomial_evaluation {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def height_bound_expression_height_and_lattice_definitions {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  combined_height e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def infinite_place_height_inequality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (h_infinite_place : InfinitePlace K → Fin m → Fin (m + 1)) (main_upper_bound_expression : FinitePlace K → Fin m → Fin (m + 1)),
          pair_nonvanishing_indexed_family (unit_vector_matrix m) T h_infinite_place main_upper_bound_expression ∧
            (m : ℝ) * degree_weight_finsupp y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (∑ l, y l)) ≤
              normalized_log_sum_height_and_lattice_definitions (unit_vector_matrix m) T h_infinite_place main_upper_bound_expression y

open Classical in
def finite_place_height_inequality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (h_infinite_place : InfinitePlace K → Fin m → Fin (m + 1)) (main_upper_bound_expression : FinitePlace K → Fin m → Fin (m + 1)),
          pair_nonvanishing_indexed_family (unit_vector_matrix m) (insert v T) h_infinite_place main_upper_bound_expression ∧
            (m : ℝ) * degree_weight_finsupp y + Real.log (finite_place_sup_norm v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              normalized_log_sum_height_and_lattice_definitions (unit_vector_matrix m) (insert v T) h_infinite_place main_upper_bound_expression y ∧
            Real.log (product_abs_norms_finite_places (insert v T)) ≤
              Real.log (product_abs_norms_finite_places T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def sup_range_function (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def schmidt_subspace_main_property : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, vanishing_bound_uniform R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), multiplicative_independence_height_and_lattice_definitions α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((sup_range_function R n e d : ℝ) + 1) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, weighted_polynomial_evaluation α P ι k l ∧
            (∀ l, weighted_polynomial_evaluation α P ι k l ≠ 0) ∧ ∑ l, weighted_polynomial_evaluation α P ι k l ≠ 0 ∧
            no_proper_subsum_zero (Fin.cons (-(∑ l, weighted_polynomial_evaluation α P ι k l)) (weighted_polynomial_evaluation α P ι k) : Fin (m + 1) → K)

def auxiliary_height_estimate : Prop :=
  ∀ supported_by_K_only : ℕ → ℕ, multiplicative_order_height_bound supported_by_K_only →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), multiplicative_independence_height_and_lattice_definitions α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (supported_by_K_only d : ℝ) * degree_weight_finsupp α ∧
          degree_weight_finsupp (weighted_polynomial_evaluation α P ι k) ≤ k * degree_weight_finsupp α + m * height_bound_expression_height_and_lattice_definitions e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ supported_by_K_only d * (degree_weight_finsupp (weighted_polynomial_evaluation α P ι k) + 2 * height_bound_expression_height_and_lattice_definitions e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (weighted_polynomial_evaluation α P ι k l) ≠ v (weighted_polynomial_evaluation α P ι k l')) → v ∈ T) ∧
              Real.log (product_abs_norms_finite_places T) ≤ 4 * d * m * height_bound_expression_height_and_lattice_definitions e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * height_bound_expression_height_and_lattice_definitions e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * height_bound_expression_height_and_lattice_definitions e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ height_bound_expression_height_and_lattice_definitions e α P k ∧
          height_bound_expression_height_and_lattice_definitions e α P k ≤
            (1 + e) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def threshold_bound_formula_height_and_lattice_definitions (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def key_inequality_lemma : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), threshold_bound_formula_height_and_lattice_definitions s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def sup_rank_bound (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def main_threshold (A R : ℕ → ℕ → ℕ → ℕ) (supported_by_K_only : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  threshold_bound_formula_height_and_lattice_definitions (sup_rank_bound A n d t) (supported_by_K_only d) n e d t + sup_range_function R n e d + 1

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
