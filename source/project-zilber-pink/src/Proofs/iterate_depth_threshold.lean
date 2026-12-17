module
public import Proofs.depth_threshold_counting_2

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds

theorem succ_recurrence_depth_threshold_counting (γ e : ℝ) (N : ℕ) : fold_list γ e (N + 1) = scaled_length γ e (fold_list γ e N) :=
  Function.iterate_succ_apply' (scaled_length γ e) N 0

theorem zero_eq_zero_depth_threshold_counting (γ e : ℝ) : fold_list γ e 0 = 0 := rfl

theorem nonneg_depth_threshold_counting_3 (γ e : ℝ) (N : ℕ) : 0 ≤ fold_list γ e N := by
  cases N with
  | zero => rw [zero_eq_zero_depth_threshold_counting]
  | succ N => rw [succ_recurrence_depth_threshold_counting]; exact nonneg_depth_threshold_counting_4 _ _ _

theorem monotone_in_gamma_depth_threshold_counting (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => fold_list γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [zero_eq_zero_depth_threshold_counting, zero_eq_zero_depth_threshold_counting]
  | succ N ih => rw [succ_recurrence_depth_threshold_counting, succ_recurrence_depth_threshold_counting]; exact mono_weighted_analytic_order_sum h ih

theorem nonpos_gamma_zero {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : fold_list γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [succ_recurrence_depth_threshold_counting, ih]
    funext i
    simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma, fin_pred, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem homogeneous_depth_threshold_counting_2 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : fold_list (τ * γ) (τ * e) N = τ • fold_list γ e N := by
  induction N with
  | zero => rw [zero_eq_zero_depth_threshold_counting, zero_eq_zero_depth_threshold_counting, smul_zero]
  | succ N ih => rw [succ_recurrence_depth_threshold_counting, succ_recurrence_depth_threshold_counting, ih, smul_character_orthogonality_independence hτ]

theorem consecutive_diff_bound (γ e : ℝ) (N i : ℕ) :
    0 ≤ fold_list γ e N i - fold_list γ e N (i + 1) ∧ fold_list γ e N i - fold_list γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [zero_eq_zero_depth_threshold_counting]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [succ_recurrence_depth_threshold_counting]; exact preserves_bounded_decrement ih i

theorem antitone_depth_threshold_counting (γ e : ℝ) (N : ℕ) : Antitone (fold_list γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(consecutive_diff_bound γ e N i).1]

theorem continuous_in_gamma (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => fold_list γ e N i := by
  induction N generalizing i with
  | zero => simp only [zero_eq_zero_depth_threshold_counting, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [succ_recurrence_depth_threshold_counting, scaled_length, scaled_error_bound_gamma, error_bound_no_gamma, fin_pred]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end additive_combinatorics_sieve.CoefficientData
