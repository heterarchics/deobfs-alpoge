module

public import Mathlib

@[expose] public section

open Finset
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem sum_over_function_updates (q : Q) (f : (Q → A) → ℝ) :
    ∑ z : Q → A, ∑ a, f (Function.update z q a) = Fintype.card A * ∑ z, f z := by
  have h := Fintype.sum_equiv (Function.Involutive.toPerm
    (fun p : (Q → A) × A => (Function.update p.1 q p.2, p.1 q)) fun _ => by simp) _
    (fun p => f p.1) fun _ => rfl
  simpa [Fintype.sum_prod_type, mul_sum, Function.Involutive.toPerm] using h

theorem product_bound_by_card_power_truncated_pattern_sum_bounds (tag_of : Q → ℕ) (P : Q → (Q → A) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ q z, 0 ≤ P q z)
    (not_indep_x : ∀ q q' z a, q' ≠ q → tag_of q ≤ tag_of q' → P q (Function.update z q' a) = P q z)
    (hsum : ∀ q z, ∑ a, P q (Function.update z q a) ≤ c) :
    ∑ z, ∏ q, P q z ≤ c ^ Fintype.card Q := by
  have key (s : Finset Q) :
      (Fintype.card A : ℝ) ^ #s * ∑ z, ∏ q ∈ s, P q z ≤ c ^ #s * Fintype.card (Q → A) := by
    refine Finset.induction_on_max_value tag_of s (by simp) fun a s ha hmax ih => ?_
    have hinv (z : Q → A) (b : A) : ∏ q ∈ s, P q (Function.update z a b) = ∏ q ∈ s, P q z :=
      prod_congr rfl fun q hq => not_indep_x q a z b (by rintro rfl; exact ha hq) (hmax q hq)
    have hA : (Fintype.card A : ℝ) * ∑ z, ∏ q ∈ insert a s, P q z ≤ c * ∑ z, ∏ q ∈ s, P q z := by
      rw [← sum_over_function_updates a, mul_sum]
      simp_rw [prod_insert ha, hinv, ← sum_mul]
      exact sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hsum a z) (prod_nonneg fun q _ => h0 q z)
    rw [card_insert_of_notMem ha, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hA (pow_nonneg (Nat.cast_nonneg (Fintype.card A)) #s),
      mul_le_mul_of_nonneg_left ih hc]
  cases isEmpty_or_nonempty (Q → A)
  · simp [pow_nonneg hc]
  have h := key univ
  rw [card_univ, ← Nat.cast_pow, ← Fintype.card_fun] at h
  nlinarith [(Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card (Q → A))]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
