module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.spectral_frame_parameters
public import Proofs.geometric_grid_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem lambda_at_least_100 (hH : uniform_nonempty_property) : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ}
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → grid_function_type} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → z ≤ witt_vector_root_data →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.field_sieve_data sc Q (approx_bound_fn h η P α)) := by
  intro c'
  obtain ⟨h_threshold, C₀, hs⟩ := existence_of_bounded_approximation_zero_shift hH
  refine ⟨h_threshold, C₀, fun ce hce => ?_⟩
  obtain ⟨cs, hcs⟩ := hs ce hce
  refine ⟨max cs (max c' 2), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η M z σ P m e hx st hm hP hz he
  have hc1 : cs ≤ max cs (max c' 2) := le_max_left _ _
  have norm_inv_two_complex_le_one : c' ≤ max cs (max c' 2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 2 ≤ max cs (max c' 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have sup := (hcs (w := w) (U := sc.T / 4) hx (partial_rref_form.mono hx hc1 le_rfl le_rfl st) hm le_rfl).1
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_prod_ne_zero : x ^ 2 ≤ sc.T := (pow_le_pow_right₀ hx hc3).trans st.transcendental_adjoin_dedekind_finite.sc_T_lower_bound
  have valuation_ring_hom_prop : x ≤ sc.T / 10 := by
    by_contra H
    push_neg at H
    have h1 : sc.T / 10 * (sc.T / 10) < x * x := mul_lt_mul'' H H (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ sc.T by linarith)]
  have hn : (sc.n : ℝ) ≤ sc.T / 10 + 1 := by
    have h1 : (sc.n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast st.transcendental_adjoin_dedekind_finite.n_le_two_en
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := st.step.ge
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans st.step.pow_le
  have hΘ : Θ ≤ sc.T / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right h_theta_ge_100 (show (0 : ℝ) ≤ Θ by linarith)]
  have h_diff_in_ideal_2 : witt_vector_root_data ≤ sc.T / 100 := st.w_le_theta.trans hΘ
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have h_last_bound_3 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hnl : (sc.n : ℝ) * Real.log 2 ≤ (sc.T / 10 + 1) * 0.6931471808 :=
    mul_le_mul hn h_log_two_2.le h_last_bound_3 (by linarith)
  have h_triple_2 : (0 : ℝ) ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_last_bound_3
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans st.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : 0 < h * sc.T := mul_pos (by linarith) (by linarith)
  have h_log_bound_51 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have h_case : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c' : ℝ) ≤ ((max cs (max c' 2) : ℕ) : ℝ) := by exact_mod_cast norm_inv_two_complex_le_one
    nlinarith [st.log_bound_31]
  have nonvanishing_log_representation : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  refine ⟨fun α => ?_, fun α => ?_, ?_⟩
  · have hp : (h * sc.T) ^ c' ≤ (2 : ℝ) ^ (2 * sc.n) := by
      rw [← Real.log_le_log_iff (pow_pos h_mem_t _) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · obtain ⟨h1, h2⟩ := he α
    rw [nonvanishing_log_representation]
    push_cast
    nlinarith
  · intro α Q _ h_q_plus_one_bound card_lower_bound_5
    obtain ⟨h1, h2⟩ := he α
    have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hlo : Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_q_plus_one_bound)
    have hhi : Real.log Q ≤ Real.log ((2 ^ (e α + 2 * sc.n + e α) : ℕ) : ℝ) :=
      Real.log_le_log q_pos_3 (by rw [pow_add]; exact_mod_cast card_lower_bound_5)
    rw [nonvanishing_log_representation] at hlo hhi
    push_cast at hlo hhi
    exact (sup (P α) (hP α)).1 Q (by nlinarith) (by nlinarith)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results
