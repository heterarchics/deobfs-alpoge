import Proofs.diophantine_complexity_bounds

namespace bounded_height_framework.adelic_transcendence_setup

private lemma arithmetic_inequalities_for_linear_index (j : ℕ) (hj : 2 ≤ j) : 4 ≤ linear_index j ∧ 86 * j + 11 ≤ 11 * (2 * linear_index j + 5) := by
  unfold linear_index
  omega

private lemma depth_at_least_sixteen (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ linear_index j := Nat.pow_le_pow_right (by norm_num) (arithmetic_inequalities_for_linear_index j hj).1

private lemma cubic_bound_on_size (j : ℕ) : (scaled_j j + 2) ^ 3 * (composite_bound_b j + 1) ≤ size j := by
  unfold size auxiliary_degree_bound_diophantine_complexity_bounds
  omega

theorem base_counting_bound_implies_conjunction_of_bounds : conjunction_of_bounds := by
  intro j hj
  have hL := (arithmetic_inequalities_for_linear_index j hj).2
  have hm := depth_at_least_sixteen j hj
  have log_height_upper_bound_height_bounds_and_monotonicity := cubic_bound_on_size j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold exp_dominance_condition composite_bound_b composite_bound_a mem_and_inv_mem_implies_reduction_nonzero scaled_j
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * linear_index j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold mem_and_inv_mem_implies_reduction_nonzero
    omega
  · have hr : 3 * scaled_j j + 5 ≤ (scaled_j j + 2) ^ 3 := by
      generalize scaled_j j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (scaled_j j + 2) ^ 3 ≤ (scaled_j j + 2) ^ 3 * (composite_bound_b j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ composite_bound_b j + 1 := by
      unfold composite_bound_b mem_and_inv_mem_implies_reduction_nonzero
      nlinarith
    have : composite_bound_b j + 1 ≤ (scaled_j j + 2) ^ 3 * (composite_bound_b j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end bounded_height_framework.adelic_transcendence_setup
