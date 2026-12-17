module
public import Proofs.punctured_index_shift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def weighted_entropy_sum_gap_condition_sieve_construction (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (grid_function_type.exists_J_prime_halved fun j => f ℓ j + s - m).wt η m 0 (log_threshold_exponent η)

def inductive_step_with_growth (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_extra_7 : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, h_lo_eq_a ≤ e α ∧ (e α : ℝ) + 1 ≤ h_embedding_eq_2) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) * Real.log 2 + bool_prod_fin_succ2 ≤ h_decomp_data_3 →
    R + bounded_kernel_set ≤ decomp_proximity → 0 ≤ o → o + modular_forms_units_bounds ≤ h_weight_bound_13 → 0 ≤ ε → ε ≤ h_decomp_proximity → Uc ≤ U →
    h_embedding_eq_2 * Real.log 2 + h_extra_7 ≤ Uc →
    ∀ st : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε,
      ∃ st' : combined_hypothesis_type_with_grid w sc h η m f (shift_exponents_at_s e s) (A - 2 * θ)
          (D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s) * Real.log 2 + bool_prod_fin_succ2) (R + bounded_kernel_set) (o + modular_forms_units_bounds) (ε + h_decomp_weight),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate (A - 2 * θ) (wrapped_shifted_frequency_grid m f))) st'.y lo (Uc - h_b_bound) (δ + h_delta_eq_2)

def inductive_step_initial_update (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_extra_7 : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, h_lo_eq_a ≤ e α ∧ (e α : ℝ) + 1 ≤ h_embedding_eq_2) →
    h_lo_eq_a ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ h_embedding_eq_2 → A ≤ 1 → 0 ≤ D → D + bool_prod_fin_succ2 ≤ h_decomp_data_3 → R + bounded_kernel_set ≤ decomp_proximity → 0 ≤ o → o + modular_forms_units_bounds ≤ h_weight_bound_13 →
    Uc ≤ U → h_embedding_eq_2 * Real.log 2 + h_extra_7 ≤ Uc →
    ∀ st : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε,
      ∃ st' : combined_hypothesis_type_with_grid w sc h η m f (Function.update e 0 e₀) A (D + bool_prod_fin_succ2) (R + bounded_kernel_set) (o + modular_forms_units_bounds) (ε + h_decomp_weight),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st'.y lo (Uc - h_b_bound) (δ + h_delta_eq_2)

end spectral_character_approximation.subexponential_matrix
