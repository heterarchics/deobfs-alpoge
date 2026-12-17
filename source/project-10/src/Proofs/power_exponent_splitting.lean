module
public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private lemma power_monotone_exponent_le_5_6 {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma power_split_exponent_5_6 {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem main_result_25 : combined_bounds_implies_property := by
  intro C h_intro_42 hAx mid_bound n X hX S hS
  classical
  have h_x_nonneg : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let is_on_axis : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (max_cubic_quadratic q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ is_on_axis q
  have hcard : (S.card : ℝ) =
      (S.filter is_on_axis).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) is_on_axis,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter is_on_axis).card : ℝ) ≤
      cubic_tower_bound n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨q_in_set, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q q_in_set
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (power_monotone_exponent_le_5_6 hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (mid_bound X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_intro_42 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨q_ne_zero_x, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨q_in_set, hq⟩ := Finset.mem_filter.mp q_ne_zero_x
      obtain ⟨hr, hd, hc⟩ := hS q q_in_set
      simp only [is_on_axis, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, power_split_exponent_5_6 h_x_nonneg]
  rw [hcard]
  push_cast [bound_with_offset]
  linarith

end valuation_height_bounds_4.abc_discriminant_gcd
