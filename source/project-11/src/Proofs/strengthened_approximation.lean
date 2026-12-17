import Proofs.height_lattice_definitions
import Proofs.base_lift_parameters

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

def diophantine_approximation_property_witt_vector_filtration_2 (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_infinite_place : InfinitePlace F → Fin q) (main_upper_bound_expression : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (good_element_condition_valuation_integrality_spectral_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    (eight_N_f_t_plus_one N q t : ℝ) * Real.log (product_abs_norms_finite_places T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → degree_weight_finsupp ξ ≤
        J / ((u : ℝ) + 1)

def strengthened_approximation_property (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_infinite_place : InfinitePlace F → Fin q) (main_upper_bound_expression : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_log_sum_height_and_lattice_definitions T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (good_element_condition_valuation_integrality_spectral_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    (eight_N_f_t_plus_one N q t : ℝ) * Real.log (product_abs_norms_finite_places T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → degree_weight_finsupp ξ ≤
        J / ((u : ℝ) + 1)

def strengthened_implies_base : Prop := ∀ good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, strengthened_approximation_property good_element_condition_valuation_integrality_spectral_2 → diophantine_approximation_property_witt_vector_filtration_2 (shifted_bound_function_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2)

def adjusted_parameter_sum (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  doubled_bound_function good_element_condition_valuation_integrality_spectral_2 N q d t u + eight_N_f_t_plus_one N q (2 * t + 1)

def base_implies_transformed : Prop := ∀ good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, diophantine_approximation_property_witt_vector_filtration_2 good_element_condition_valuation_integrality_spectral_2 → main_height_bound_statement_height_and_lattice_definitions (adjusted_parameter_sum good_element_condition_valuation_integrality_spectral_2)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
