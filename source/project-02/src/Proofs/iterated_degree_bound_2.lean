import Proofs.cardinality_order_bounds

noncomputable section
namespace bounded_height_framework.Flat.One
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case

namespace flat_one_order_formula

theorem order_formula (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : composite_bound_at_three_flat_one_main (t + 1) = 1488 * (t + 2) := by
    simp only [composite_bound_at_three_flat_one_main, s_q_t_bound, shifted_composite_expr, composite_expr_plus_2linear, offset_q_plus_four, linear_expr_3q_plus_16]
    ring
  have hk : (composite_bound_at_three_flat_one_main (t + 1) + offset_q_plus_four 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [offset_q_plus_four]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order half_power_of_two
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end flat_one_order_formula

open flat_one_condition_d flat_one_order_formula in
theorem flat_one_iterated_degree_bound : flat_one_order_formula := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have norm_inv_two_real_le_one : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold iterated_degree_bound_function_flat_one_main ratio_def
  rw [succ_eq_18t, order_formula]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, o_is_pow_two, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [o_is_pow_two]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end bounded_height_framework.Flat.One
