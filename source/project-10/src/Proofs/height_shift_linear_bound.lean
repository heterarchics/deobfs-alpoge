module
public import Proofs.lang_height_conjecture

public section

namespace valuation_height_bounds_4

open Height Real

private lemma log_height_linear_bound_valuation_height_bounds_5 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have h₁ := logHeight₁_add_le (a * x) b
  have h₂ := logHeight₁_mul_le a x
  linarith

private lemma logheight_linear_bound {a : ℚ} (ha : a ≠ 0) (b x : ℚ) :
    logHeight₁ x ≤
      logHeight₁ (a * x + b) + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have hx : x = a⁻¹ * ((a * x + b) - b) := by field_simp; ring
  have h₁ := logHeight₁_mul_le a⁻¹ ((a * x + b) - b)
  have h₂ := logHeight₁_sub_le (a * x + b) b
  rw [logHeight₁_inv, ← hx] at h₁
  linarith

theorem height_shift_bounded_main : height_shift_bounded := by
  intro a b ha
  refine ⟨totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b, fun x ↦ ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [log_height_linear_bound_valuation_height_bounds_5 a b x]
  · linarith [logheight_linear_bound ha b x]

end valuation_height_bounds_4
