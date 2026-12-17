import Proofs.minkowski_lattice_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

def height_axioms_conjunction_height_and_lattice_definitions : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      degree_weight_finsupp (μ • x) = degree_weight_finsupp x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T h_infinite_place main_upper_bound_expression (μ • x) = lhs L T h_infinite_place main_upper_bound_expression x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < height_product_height_and_lattice_definitions x ∧ 0 ≤ degree_weight_finsupp x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → degree_weight_finsupp (fun i => x (e i)) ≤ degree_weight_finsupp x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → degree_weight_finsupp x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → degree_weight_finsupp (L r) ≤ height_with_unity_prepended (L r) ∧ height_with_unity_prepended (L r) ≤ sup_height_over_rows L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (product_abs_norms_finite_places T) ∧
      0 ≤ sup_height_over_rows L ∧ 1 ≤ place_product_bound L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
