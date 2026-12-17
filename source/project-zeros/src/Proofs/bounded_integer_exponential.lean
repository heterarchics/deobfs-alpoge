module

public import Proofs.grid_weighted_sums
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction

open spectral_character_approximation.subexponential_matrix

theorem support_finite_window {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (grid_function_type.exists_J_prime_halved f).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · intro a b hab
    simp only [grid_function_type.exists_J_prime_halved]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  · simp only [grid_function_type.exists_J_prime_halved]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have finrank_pos_3 : f k ≠ 0 := by
      intro h0
      apply kernel_nonzero_2
      simp [grid_function_type.exists_J_prime_halved, h0]
    obtain ⟨transition_matrix_existence, from_membership⟩ := hw k finrank_pos_3
    refine ⟨transition_matrix_existence, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact from_membership
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold log_threshold_exponent
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction
