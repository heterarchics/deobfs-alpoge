module
public import Proofs.zeta_approximation_sieve
public import Proofs.sieve_predicate_ops
public import Proofs.admissible_parameters

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def log_threshold_exponent (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def parameter_conditions (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def major_minor_arc_condition (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def shifted_frequency_function (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def wrapped_shifted_frequency_grid (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : grid_function_type := grid_function_type.exists_J_prime_halved (shifted_frequency_function m f α)

def evaluate_weight_function (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (wrapped_shifted_frequency_grid m f α).iterative_join h η

def power_of_two_from_index (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (power_of_two_from_index m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def total_weight_bound_gap_condition_sieve_construction (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev main_construction_type (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  approximation_data_admissible_function_sieve w sc h η (wrapped_shifted_frequency_grid m f) (power_of_two_from_index m e) (total_weight_bound_gap_condition_sieve_construction h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev combined_hypothesis_type_with_grid (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  approximation_data_admissible_function_sieve w sc h η (scale_predicate A (wrapped_shifted_frequency_grid m f)) (power_of_two_from_index m e) D R o ε

def existence_of_struct_with_lwe_rounding_property (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : main_construction_type w sc h η m f e E ρ o ε, zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m f) S.y lo U δ

end spectral_character_approximation.subexponential_matrix
