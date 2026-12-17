module

public import Proofs.diophantine_sieve_data
public import Proofs.bounded_index_compression
public import Proofs.scaled_threshold_indicator_defs
public import Proofs.weight_predicate_preservation
public import Proofs.bounded_index_compression_3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.coefficient_identity_lemmas

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem pred_iff_lt_filter_card {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, h_m_le_n_3⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem coefficient_identity_under {h₀ : ℕ} (hN : large_params_struct h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (ceiling_step_count β r + 1))
    (lv : Fin (2 ^ h₀)) :
    binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      grid_function_type.exists_J_prime_halved (fun k => count_valid_indices η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.mp l.isLt
  have h_theta_param_2 := predicate_preservation_of hN hl
  rw [scale_invariance_bounded_index_compression hN.h_pos] at h_theta_param_2
  funext j k
  have key := pred_iff_lt_filter_card
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (h_theta_param_2.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := h_theta_param_2.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : count_valid_indices η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (l : ℕ) ν k).card := by
    unfold count_valid_indices
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < count_valid_indices η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← scale_invariance_bounded_index_compression hN.h_pos] at e
  simp only [binary_threshold_indicator, compute_shifted_sequence, grid_function_type.exists_J_prime_halved]
  exact if_congr e rfl rfl

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.coefficient_identity_lemmas
