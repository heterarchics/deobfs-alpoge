module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve

def clamped_linear_ramp (A α : ℕ) (x : ℝ) : ℝ := min 1 (max (A * x - α) 0)

private theorem sum_clamped_ramp_above_n (n : ℕ) (y : ℝ) (hy : (n : ℝ) ≤ y) :
    ∑ α ∈ Finset.range n, min 1 (max (y - α) 0) = n := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro α hα
    have h1 : α + 1 ≤ n := Finset.mem_range.mp hα
    have h2 : (α : ℝ) + 1 ≤ n := by exact_mod_cast h1
    simp only [min_def, max_def]
    split_ifs <;> linarith

private theorem sum_clamped_ramp_in_range (n : ℕ) : ∀ y : ℝ, 0 ≤ y → y ≤ n →
    ∑ α ∈ Finset.range n, min 1 (max (y - α) 0) = y := by
  induction n with
  | zero =>
    intro y h0 h1
    simp only [Nat.cast_zero] at h1
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ n ih =>
    intro y h0 h1
    rw [Finset.sum_range_succ]
    rcases le_or_gt y n with h | h
    · rw [ih y h0 h]
      have hd : min 1 (max (y - (n : ℝ)) 0) = 0 := by
        simp only [min_def, max_def]
        split_ifs <;> linarith
      rw [hd, add_zero]
    · rw [sum_clamped_ramp_above_n n y h.le]
      push_cast at h1
      simp only [min_def, max_def]
      split_ifs <;> linarith

theorem sum_clamped_linear_ramp_equals_Ax (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, clamped_linear_ramp A α x = A * x := by
  unfold clamped_linear_ramp
  exact sum_clamped_ramp_in_range A (A * x) (mul_nonneg (Nat.cast_nonneg A) hx.1)
    (mul_le_of_le_one_right (Nat.cast_nonneg A) hx.2)

theorem clamped_ramp_symmetry {A α : ℕ} (hα : α < A) (x : ℝ) :
    clamped_linear_ramp A α x + clamped_linear_ramp A (A - 1 - α) (1 - x) = 1 := by
  unfold clamped_linear_ramp
  have hle : α + 1 ≤ A := hα
  have hc : ((A - 1 - α : ℕ) : ℝ) = A - 1 - α := by
    rw [show A - 1 - α = A - (α + 1) by omega, Nat.cast_sub hle]
    push_cast
    ring
  rw [hc]
  have key : (A : ℝ) * (1 - x) - (A - 1 - α) = 1 - (A * x - α) := by ring
  rw [key]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem ramp_lower_bound_by_indicator (A α : ℕ) (x : ℝ) :
    (if (α : ℝ) + 1 ≤ A * x then (1 : ℝ) else 0) ≤ clamped_linear_ramp A α x := by
  unfold clamped_linear_ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem sum_ramp_minus_indicator_zero_above (n : ℕ) (y : ℝ) (hy : (n : ℝ) ≤ y) :
    ∑ α ∈ Finset.range n, (min 1 (max (y - α) 0) - if (α : ℝ) + 1 ≤ y then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro α hα
  have h1 : α + 1 ≤ n := Finset.mem_range.mp hα
  have h2 : (α : ℝ) + 1 ≤ n := by exact_mod_cast h1
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem sum_ramp_minus_indicator_bounded (n : ℕ) (y : ℝ) :
    ∑ α ∈ Finset.range n, (min 1 (max (y - α) 0) - if (α : ℝ) + 1 ≤ y then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt y n with h | h
    · have hd : (min 1 (max (y - (n : ℝ)) 0) - if (n : ℝ) + 1 ≤ y then (1 : ℝ) else 0) = 0 := by
        simp only [min_def, max_def]
        split_ifs <;> linarith
      rw [hd, add_zero]
      exact ih
    · rw [sum_ramp_minus_indicator_zero_above n y h.le, zero_add]
      simp only [min_def, max_def]
      split_ifs <;> linarith

theorem sum_scaled_ramp_minus_indicator_bound (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, (clamped_linear_ramp A α x - if (α : ℝ) + 1 ≤ A * x then 1 else 0) ≤
      if 0 < x ∧ x < 1 then 1 else 0 := by
  unfold clamped_linear_ramp
  by_cases h : 0 < x ∧ x < 1
  · rw [if_pos h]
    exact sum_ramp_minus_indicator_bounded A (A * x)
  · rw [if_neg h]
    have h_x_nonzero : x = 0 ∨ x = 1 := by
      rcases hx with ⟨h0, h1⟩
      by_contra kernel_nonzero_2
      push_neg at kernel_nonzero_2
      exact h ⟨lt_of_le_of_ne h0 (Ne.symm kernel_nonzero_2.1), lt_of_le_of_ne h1 kernel_nonzero_2.2⟩
    rcases h_x_nonzero with rfl | rfl
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro α _
      have hα : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      simp only [mul_zero, min_def, max_def]
      split_ifs <;> linarith
    · simp only [mul_one]
      exact (sum_ramp_minus_indicator_zero_above A A le_rfl).le

end additive_combinatorics_sieve
