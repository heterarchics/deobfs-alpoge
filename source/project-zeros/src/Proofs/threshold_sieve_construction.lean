module
public import Proofs.residue_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def indicator_sum_over_window (g : Parameters) (i₀ kl uniform_zero_bound k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.pairing_map i).indicator 1 μ else 0

theorem eval_eq_indicator_sum (g : Parameters) {κ k : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ k) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α = indicator_sum_over_window g i₀ kl uniform_zero_bound k α.2 := rfl

def threshold_ratio (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def conditional_threshold_update (g : Parameters) (i₀ kl uniform_zero_bound m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then threshold_ratio m k + (1 - threshold_ratio m k) * indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ else t row j μ

def iterative_threshold_construction (g : Parameters) (i₀ kl uniform_zero_bound m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => indicator_sum_over_window g i₀ kl uniform_zero_bound m
  | d + 1 => conditional_threshold_update g i₀ kl uniform_zero_bound m (m - (d + 1)) (iterative_threshold_construction g i₀ kl uniform_zero_bound m d)

def binarize_function (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def replace_one_with_threshold (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then threshold_ratio m k else t row j μ

def product_shift_equiv {κ m k : ℕ} (Q q' : ℕ) :
    ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) ≃ ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((extend_index_set (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((extend_index_set (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def pair_module_construction {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod Q)) (y₂ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ k → ZMod q')) :
    approximation_data_field_sieve_construction w ((is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ k → ZMod q')) :=
  matrix_word_data.add (matrix_word_data.preimage_2 Prod.fst matrix_word_data.prod_fst_is_valid y₁) (matrix_word_data.preimage_2 Prod.snd matrix_word_data.prod_snd_is_valid y₂)

def pushforward_via_equiv {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod Q))
    (y₂ : approximation_data_field_sieve_construction w (is_norm_on_R2 κ k → ZMod q')) : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod Q) :=
  matrix_word_data.push (matrix_word_data.preimage_2 (product_shift_equiv (κ := κ) (m := m) (k := k) Q q') (matrix_word_data.equiv_is_valid _) (pair_module_construction y₁ y₂))

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
