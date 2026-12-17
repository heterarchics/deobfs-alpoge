module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.step_matrix_transform

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

open Classical

theorem approximation_identity_asymptotic_existence_and_bound_estimates (g : Parameters) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (epsilon_minus_one_mem : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (exponential_decay_weight r η ⌊Real.log ε₁ / η⌋ l).iterative_join h η =
      weighted_sum_indicator_sieve_approximation_main_theorems g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : is_norm_on_R2 κ r) := by
  have h_cc_nonzero : 0 < η := hη ▸ g.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 50 := hη ▸ g.eta_bound_7
  have hh : 0 < h := hβ ▸ mul_pos g.beta_pos_x (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) h_cc_nonzero.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have nonvanishing_log_representation : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [nonvanishing_log_representation, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) h_cc_nonzero.le)).symm
  generalize exists_compatible_beta : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize h_coeff_integrality : ⌈Real.log 2 / η⌉₊ = uniform_zero_bound at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : weighted_sum_indicator_sieve_approximation_main_theorems g kl kl uniform_zero_bound ((k, l) : is_norm_on_R2 κ r) =
      weighted_sum_indicator_sieve_approximation_main_theorems (Base.make_decay_params h η hh h_cc_nonzero eta_le_one kl uniform_zero_bound) kl kl uniform_zero_bound ((k, l) : is_norm_on_R2 κ r) := by
    unfold weighted_sum_indicator_sieve_approximation_main_theorems Parameters.pairing_map
    rw [hβ', hη]
    rfl
  rw [hnt, Base.block_matrix_transform_identity hh h_cc_nonzero eta_le_one kl uniform_zero_bound]
  congr 1
  funext j k'
  simp only [exponential_decay_weight, Base.mixed_block_matrix, hfl, hce, Nat.sub_sub]

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
