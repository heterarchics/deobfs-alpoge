module

public import Proofs.sieve_predicate_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem transform_commutes_with_map_main_sieve_comparison_estimate (P : grid_function_type) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) :
    grid_function_type.iterative_join (fun j k => f (P j k)) h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs <;> simp [hf]

theorem transform_preserves_bound {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k hjk => h4 j k fun h0 => hjk (by simp [h0, hf])⟩

theorem exists_smoothed_quantities {σ : Type} {T lo U : ℝ} (hT : 10 ≤ T) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q₀ Q₂ : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q₂ α) ∧ (∀ α, q α ≤ Q₀ α) ∧
      (∀ α, (Q₀ α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_u_exists : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_sq_le_pow4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast (NeZero.pos (q α))
  have h_choose_property : ∀ α, (q α : ℝ) ≤ Real.exp (U - 30 * Real.log T) := fun α => by
    rw [← Real.exp_log (pos_power_term α)]
    exact Real.exp_le_exp.mpr (by linarith [tail_in_u α])
  have h_exp_le_3 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.mpr (by linarith)
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  set N : ℕ := ⌈T ^ 10⌉₊ with hN
  have hN1 : (T ^ 10 : ℝ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * T ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ T ^ 10 by positivity)
    linarith
  have h_pos_n : (0 : ℝ) < N := by linarith
  refine ⟨fun α => max (q α) ⌈Real.exp lo⌉₊, fun α => max (q α) ⌈Real.exp lo⌉₊ * N, fun α => ?_, fun α => ?_,
    fun α => le_max_left _ _, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)
  · exact Nat.mul_pos (lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)) (by exact_mod_cast h_pos_n)
  · push_cast
    exact mul_le_mul_of_nonneg_left hN1 (by positivity)
  all_goals
    have hB1 : 1 ≤ Real.exp (U - 30 * Real.log T) :=
      le_trans (by exact_mod_cast NeZero.one_le) (h_choose_property α)
    have hc : (⌈Real.exp lo⌉₊ : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      have := Nat.ceil_lt_add_one (Real.exp_pos lo).le
      linarith
    have hM : ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      push_cast
      exact max_le (by linarith [h_choose_property α]) hc
    have m_pos_2 : (0 : ℝ) < ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) :=
      lt_of_lt_of_le (pos_power_term α) (by exact_mod_cast le_max_left _ _)
    have h_log_ratio : lo ≤ Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) := by
      calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos lo)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
    have bound_monotone_exponent : Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + (U - 30 * Real.log T) := by
      calc _ ≤ Real.log (2 * Real.exp (U - 30 * Real.log T)) := Real.log_le_log m_pos_2 hM
        _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  · exact ⟨h_log_ratio, by linarith⟩
  · have H_product_rule : Real.log (((max (q α) ⌈Real.exp lo⌉₊ * N : ℕ)) : ℝ) =
        Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) + Real.log N := by
      rw [Nat.cast_mul, Real.log_mul m_pos_2.ne' h_pos_n.ne']
    have h_mem_cast : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have log_n_bound : Real.log N ≤ Real.log 2 + 10 * Real.log T := by
      calc Real.log N ≤ Real.log (2 * T ^ 10) := Real.log_le_log h_pos_n hN2
        _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [H_product_rule]
    exact ⟨by linarith, by linarith⟩

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
