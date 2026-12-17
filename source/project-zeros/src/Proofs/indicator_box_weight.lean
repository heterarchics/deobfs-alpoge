module
public import Proofs.step_count_height_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open spectral_character_approximation.main_sieve_estimate

def indicator_box (η : ℝ) (r : ℕ) (k₀ : ℤ) : grid_function_type := fun j k =>
  if (k₀ ≤ k ∧ k < log_two_over_eta_ceil η) ∧ j < r then 1 else 0

theorem indicator_box_property (η : ℝ) (r : ℕ) (k₀ : ℤ) : (indicator_box η r k₀).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [indicator_box]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [indicator_box]; split_ifs <;> simp
  · simp only [indicator_box]; split_ifs with h
    · omega
    · rfl
  · simp only [indicator_box] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem weight_dominated_by_indicator {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : integral_section_main Φ β r) (j : ℕ) (k : ℤ) : compute_weighted_sum (β := β) h η k₀ x j k ≤ indicator_box η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (total_step_count β r : ℝ≥0) := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  set ω := sieve_construction_estimates.op_a r η k₀ (x.1.2 : ℕ) with hω
  have homogeneous_aeval_eq_zero_implies_zero : ∀ i j k, r ≤ j → sieve_construction_estimates.linear_decay_profile r i j k = 0 := by
    intro i j k hj
    simp only [sieve_construction_estimates.linear_decay_profile, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, sieve_construction_estimates.linear_decay_profile r i j k ≤ 1 := by
    intro i j k
    simp only [sieve_construction_estimates.linear_decay_profile]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have omega_bound_6 : ω j k ≤ 1 := by
    simp only [hω, sieve_construction_estimates.op_a]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have h_orthogonal_nilpotent : (¬ (k₀ ≤ k ∧ k < log_two_over_eta_ceil η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, sieve_construction_estimates.op_a]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact homogeneous_aeval_eq_zero_implies_zero _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [compute_weighted_sum, main_approximation_existence, indicator_box]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : conditional_selector h η β r k₀ ω j k ≤ 1 := by
      simp only [conditional_selector]; split_ifs
      · exact omega_bound_6
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : conditional_weight_function h η β r k₀ ω j k ≤ 2 * r := by
      simp only [conditional_weight_function]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left omega_bound_6 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ ω j k + conditional_weight_function h η β r k₀ ω j k
        ≤ ((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (total_step_count β r : ℝ≥0) := by
        rw [mul_one]
        have : ceiling_step_count β r - (x.2 : ℕ) + 2 * r ≤ total_step_count β r := by unfold total_step_count; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := h_orthogonal_nilpotent (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : conditional_selector h η β r k₀ ω j k = 0 := by
      simp only [conditional_selector]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : conditional_weight_function h η β r k₀ ω j k = 0 := by
      simp only [conditional_weight_function]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
