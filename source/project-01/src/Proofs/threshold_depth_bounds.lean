import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open bounded_height_framework_2.V.height_bound_roth_theorem

private lemma threshold_lower_bounds_germ_extension_and_height_bounds (h : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) :
    a ≤ iterate_Q a β ∧ 2 ^ (β + 1) ≤ iterate_Q a β ∧ 1 ≤ iterate_Q a β := by
  have hR : exponential_bound_height_bound_roth_theorem a β ≤ iterate_Q a β := by
    have h1 : exponential_bound_height_bound_roth_theorem a β ≤ tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β) :=
      (h.1 0 0 (exponential_bound_height_bound_roth_theorem a β) (exponential_bound_height_bound_roth_theorem a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ iterate_Q a β := by
    intro k hk
    refine le_trans (b := exponential_bound_height_bound_roth_theorem a β) ?_ hR
    rw [exponential_bound_height_bound_roth_theorem]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))

private lemma size_lower_bound_polynomial (h : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β L d : ℕ) (hd : d ≤ a) :
    4 * iterate_Q a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := threshold_lower_bounds_germ_extension_and_height_bounds h a β
  set A := iterate_Q a β
  set L' := L + threshold_power A 1 + threshold_power A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', threshold_power]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le

private lemma depth_linear_bound_germ_extension_and_height_bounds (h : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β L : ℕ) (hL : iterate_Q a β ≤ L) :
    L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := threshold_lower_bounds_germ_extension_and_height_bounds h a β
  set A := iterate_Q a β
  have hm : 1 ≤ summand_weight (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have complexification_tensor_lift_2 : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have not_indep_x : c ^ 9 ≤ depth a β := by
    simp only [depth, threshold_power]; exact Nat.le_mul_of_pos_right _ hm
  have reduction_coordinate_height_dichotomy : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have phi_preserves_sum_condition : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + threshold_power A 1 + threshold_power A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [threshold_power, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) complexification_tensor_lift_2; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ not_indep_x

private lemma combined_size_depth_exponential_bound (h : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β L m d : ℕ) (hd : d ≤ a) (hL : iterate_Q a β ≤ L) :
    4 * iterate_Q a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := depth_linear_bound_germ_extension_and_height_bounds h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (size_lower_bound_polynomial h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _

theorem parameter_inequality_chain_assembly : parameter_inequality_chain_germ_extension_and_height_bounds := by
  intro h a β X L m d J ha hd hX hL left_kernel_of_one_minus_eps
  dsimp only
  have logHeight_nat_bound := combined_size_depth_exponential_bound h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := threshold_lower_bounds_germ_extension_and_height_bounds h a β
  generalize depth a β * L = D at left_kernel_of_one_minus_eps logHeight_nat_bound
  generalize iterate_Q a β = A at hA logHeight_nat_bound ⊢
  generalize L + threshold_power A 1 + threshold_power A 6 = K at logHeight_nat_bound ⊢
  have rank_subset_le : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = iterated_schwartz_lemma_alg_closed at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have h_log_nonneg_5 : 1 ≤ iterated_schwartz_lemma_alg_closed := by rw [hM]; nlinarith
  have log_bound : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast logHeight_nat_bound) (by linarith)).trans left_kernel_of_one_minus_eps
  push_cast at log_bound
  clear logHeight_nat_bound
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * iterated_schwartz_lemma_alg_closed ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have house_pow_le_pow_house : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast house_pow_le_pow_house
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have h_det_norm_lower_bound : 8 * iterated_schwartz_lemma_alg_closed ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * iterated_schwartz_lemma_alg_closed := by
      have z_sub_x_ne_zero : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right z_sub_x_ne_zero (by linarith)
    rw [e1, e2]; linarith

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
