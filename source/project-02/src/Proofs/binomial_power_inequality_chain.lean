import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem pow_mono_bound.two_pow_q_le_C {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : (a + 1) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_right ih ha
    simp only [pow_succ] at *
    push_cast
    nlinarith [show 0 ≤ ((r : ℝ) + 1) * (a + 1) ^ r by positivity]

theorem implication_a_to_b_result : order_discriminant_implies_bounded_difference := by
  intro conditional_select r
  refine ⟨4 * 2 ^ r + 2, by positivity, fun G _ C valuation_subring_integrality_condition_def l X w P hP N hN c hc he => ?_⟩
  have co := w.toconvex_cone_data
  obtain ⟨ω, h0, h1, h2⟩ := conditional_select G C valuation_subring_integrality_condition_def r l X w P hP N hN c hc he
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (r * l P N / ω))
  rw [max_le_iff, div_le_iff₀ h0] at ha
  have ha0 : 0 < a := by exact_mod_cast ha.1
  have imaginary_part_inequality := ha.1
  obtain ⟨A, hA, k, hk, h3, h4⟩ := h1 (ω / (2 * a)) (by positivity)
  refine ⟨A, hA, k, hk, h3, ?_⟩
  have m1 := co.convex_set_nat_smul_mem hA ha0
  have double_poly_map := co.convex_set_nat_smul_mem hP hk
  have implication_chain_7 := co.convex_set_nat_smul_mem hN hk
  have h5 := h2 _ (co.computable_add_bounded_height_framework _ m1 _ double_poly_map) _ implication_chain_7 ((a + 1) * k) (by positivity)
    (by convert co.convex_set_nat_smul_mem_all h3 a using 1; module)
  have reduction_coordinate_height_dichotomy := w.lower _ m1 _ double_poly_map
  have h7 := w.upper _ m1 _ double_poly_map _ double_poly_map _ implication_chain_7 a
    (by convert co.convex_set_nat_smul_mem_all (co.add_closed _ h3 _ (co.sub implication_chain_7)) a using 1; module) (by simpa using co.zero)
  rw [w.hom A hA A hA a a ha0 ha0, w.hom A hA P hP a k ha0 hk] at reduction_coordinate_height_dichotomy
  rw [w.hom A hA N hN a k ha0 hk, w.hom P hP N hN k k hk hk, ← pow_succ] at h7
  push_cast at h5
  rw [mul_pow] at h5
  have hK : (0 : ℝ) < k ^ (r + 1) := by positivity
  generalize (k : ℝ) ^ (r + 1) = K at *
  have z_sub_x_ne_zero : l (a • A + k • P) (k • N) - a ^ r * k * l A N ≤ (a + 1) ^ r * (ω * K) := by
    refine le_of_mul_le_mul_left (h7.trans ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show r * l P N ≤ (a + 1) * ω by linarith)
      (show (0 : ℝ) ≤ (a + 1) ^ r * K by positivity)]
  have h_sub_ne_zero : ((a : ℝ) + 1) ^ r ≤ 2 ^ r * a ^ r := by rw [← mul_pow]; gcongr; linarith
  have eval_sum_result_2 := mul_le_mul_of_nonneg_right (pow_mono_bound.two_pow_q_le_C a.cast_nonneg r) (mul_pos h0 hK).le
  have hd_one_one : a * (ω * K) - ω * K / 2 ≤ a * l A A := by
    convert mul_le_mul_of_nonneg_left h4 a.cast_nonneg using 1
    field_simp
  have hW := mul_pos h0 hK
  rw [mul_left_comm] at h5
  generalize ω * K = W at *
  have h12 : W ≤ 2 * l A A := le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < a by positivity)
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp : (0 : ℝ) < a ^ r := by positivity
  have h13 : k * (l A P - l A N) ≤ (2 * 2 ^ r + 1) * W := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r + 1) * a ^ r by positivity)
    have e1 := mul_le_mul_of_nonneg_left z_sub_x_ne_zero (show (0 : ℝ) ≤ r + 1 by positivity)
    have e2 := mul_le_mul_of_nonneg_left hd_one_one hp.le
    have eval_one_neg_three_sum_twelve := mul_le_mul_of_nonneg_left h_sub_ne_zero (show (0 : ℝ) ≤ (r + 1) * W by positivity)
    have eval_one_plus_three_sum_twelve : 0 ≤ r * (a ^ r * W) := by positivity
    have eval_zero_neg_poly_eq_t_minus_three_sq := mul_pos hp hW
    rw [pow_succ (a : ℝ)] at eval_sum_result_2
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * 2 ^ r + 1 by positivity)]

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
