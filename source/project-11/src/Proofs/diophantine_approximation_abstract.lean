import Proofs.computable_solution_bounds
import Proofs.height_lattice_definitions
import Proofs.uniform_height_bound_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def height_bound_condition_height_and_lattice_definitions (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (product_abs_norms_finite_places T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (minkowski_bound_constant K h₁ + S₀) ≤ h →
      degree_weight_finsupp (max_minors_matrix (restrict_columns x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3 : Prop :=
  ∀ (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn : ℕ → ℕ → ℕ → ℕ), main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2 → log_product_bound_property C₃ →
    lattice_reduction_bound_property aux_param_fn → determinant_multiplicative_property → determinant_valuation_bound_polynomial_system_degree_bounds_2 → determinant_ultrametric_bound_polynomial_system_degree_bounds_2 →
        minor_orthogonality_existence → height_bound_condition_height_and_lattice_definitions (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn)

def four_pow_n_times_n_n_plus_one (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def abstract_diophantine_with_growth_statement : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), diophantine_approximation_existence_polynomial_system_degree_bounds →
    log_product_bound_property C₃ → span_equality_bound C₇ → submodule_dimension_bound_height_and_lattice_definitions → orthogonal_vector_height_bound_polynomial_system_degree_bounds_2 →
        scaling_existence_polynomial_system_degree_bounds Cₛ → integral_scaling_existence_polynomial_system_degree_bounds w_complexity →
    height_bound_condition_height_and_lattice_definitions G → uniform_separate_height_bound (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity) four_pow_n_times_n_n_plus_one

def number_field_submodule_nonrepresentability : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    is_special_submodule (unit_vector_matrix (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ no_proper_subsum_vanishes x

def abstract_diophantine_with_nonrepresentability : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), diophantine_approximation_existence_polynomial_system_degree_bounds →
    log_product_bound_property C₃ → span_equality_bound C₇ → integral_scaling_existence_polynomial_system_degree_bounds w_complexity → height_bound_condition_height_and_lattice_definitions G →
        number_field_submodule_nonrepresentability →
    uniform_height_bound_height_and_lattice_definitions_3 fun n d t => iteration_complexity_parameter G C₃ C₇ (fun _ _ _ => 0) w_complexity n (n + 1) d t

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
