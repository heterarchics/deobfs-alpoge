import Proofs.roth_theorem_height_2
import Proofs.size_tower_growth_bounds

namespace bounded_height_framework_2.V.height_bound_roth_theorem
open diophantine_approximation_height_bounds (is_scalar_tower_map)

namespace arithmetic_power_inequalities

theorem log2_of (a β : ℕ) : Nat.log 2 (exponential_bound_height_bound_roth_theorem a β) = (a + 11) ^ 163 * (β + 1) :=
  Nat.log_pow (by norm_num) _

theorem as_power_of_two (a β : ℕ) :
    iterate_Q a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [iterate_Q, tower_exponent_bound_height_bound_roth_theorem, log2_of, ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = R
  rw [show 32 ^ (0 + 2) * (R + 6) * 4 = 4096 * (R + 6) by ring]

theorem power_bound_arithmetic_power_inequalities (l : ℕ) : threshold_power (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11)) := by
  have h : 1000 * (2 ^ l + 1) ≤ 2 ^ (l + 11) := by
    have h1 := Nat.one_le_two_pow (n := l)
    have h2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [pow_add, h2]
    omega
  rw [threshold_power, mul_comm 9, pow_mul]
  exact Nat.pow_le_pow_left h 9

theorem bounded_by_m_plus_one (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) :
    depth a β ≤ 2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) := by
  rw [depth, as_power_of_two, pow_add]
  refine Nat.mul_le_mul (power_bound_arithmetic_power_inequalities _) ?_
  have h := hM.2 (a ^ 2 + 1) (2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)))
  rwa [Nat.log_pow (by norm_num), show a ^ 2 + 1 + 1 = a ^ 2 + 2 by ring] at h

theorem polynomial_lt_power_bound (a : ℕ) :
    24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3) < 10 ^ 4 * (a + 1) ^ 3 := by
  nlinarith [Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]

theorem exponential_product_lt_power (a : ℕ) :
    2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) := by
  have hx : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have bounded_height_and_index_main_implication : 2 ^ (a + 5) = 2 ^ (a + 1) * 16 := by ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 2 ^ (2 * a + 10) = 2 ^ (a + 1) * 2 ^ (a + 1) * 256 := by ring
  have phi_preserves_sum_condition : 2 ^ (2 * a + 3) = 2 ^ (a + 1) * 2 ^ (a + 1) * 2 := by ring
  have h1 : a + 11 ≤ 2 ^ (a + 5) := by rw [bounded_height_and_index_main_implication]; omega
  have h2 : 100 * (a ^ 2 + 2) ≤ 2 ^ (2 * a + 10) := by
    rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h3 : 2 * a ^ 2 + 2 ≤ 2 ^ (2 * a + 3) := by
    rw [phi_preserves_sum_condition]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h4 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) ≤ 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2))) := by
    rw [pow_mul 2]; exact Nat.pow_le_pow_left h2 _
  have h5 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10 ≤
      2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) := by
    have reduction_coordinate_height_dichotomy := Nat.one_le_two_pow (n := (2 * a + 10) * (10 * (a ^ 2 + 2)))
    have h7 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [pow_add, h7]
    omega
  have z_sub_x_ne_zero : (a + 11) ^ 652 ≤ 2 ^ ((a + 5) * 652) := by
    rw [pow_mul]; gcongr
  calc 2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2)
      ≤ 2 ^ 24 * 2 ^ ((a + 5) * 652) * 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) * 2 ^ (2 * a + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ z_sub_x_ne_zero) h5) h3
    _ = 2 ^ (24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (10 ^ 4 * (a + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (polynomial_lt_power_bound a)

theorem combined_polynomial_inequality {R l M q A c B : ℕ} (hR : 1 ≤ R) (hl : l = 4096 * (R + 6)) (hq : 1 ≤ q)
    (hA : R ≤ A * c) (hB : 2 ^ 24 * A * (M + 10) * q < B) (hc : 1 ≤ c) :
    (9 * (l + 11) + M * (l + 3)) * q + l < B * c := by
  have e2 : l ≤ q * (l + 11) := by nlinarith
  have phi_preserves_sum_condition : M * (l + 3) * q ≤ M * (l + 11) * q := by gcongr; norm_num
  have bounded_rational_projection_from_linear_map : l + 11 ≤ 2 ^ 24 * (A * c) := by
    generalize A * c = y at hA
    omega
  calc (9 * (l + 11) + M * (l + 3)) * q + l
      ≤ (M + 10) * q * (l + 11) := by nlinarith
    _ ≤ (M + 10) * q * (2 ^ 24 * (A * c)) := Nat.mul_le_mul_left _ bounded_rational_projection_from_linear_map
    _ = 2 ^ 24 * A * (M + 10) * q * c := by ring
    _ < B * c := Nat.mul_lt_mul_of_pos_right hB hc

theorem delta_over_36_plus_5delta_lt_one_fifth (a β : ℕ) :
    (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) *
        (2 * a ^ 2 + 2) + 4096 * ((a + 11) ^ 163 * (β + 1) + 6) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) := by
  have hR : 1 ≤ (a + 11) ^ 163 * (β + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hA : (a + 11) ^ 163 * (β + 1) ≤ (a + 11) ^ 652 * (β + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact combined_polynomial_inequality hR rfl (by omega) hA (exponential_product_lt_power a) (Nat.succ_pos β)

theorem bound_on_recursive_function_upper (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) :
    scaled_depth_bound a β < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
  calc scaled_depth_bound a β
      ≤ (2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
          (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)))
            ^ (2 * a ^ 2 + 2) * 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
        rw [scaled_depth_bound, as_power_of_two]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bounded_by_m_plus_one hM a β) _)
    _ < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (delta_over_36_plus_5delta_lt_one_fifth a β)

theorem lower_bound_on_recursive_function (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : (a + 11) ^ 163 * (β + 1) < scaled_depth_bound a β := by
  have hpos : 0 < depth a β :=
    Nat.mul_pos (binomial_coefficient_positivity _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
  have hR : ∀ R : ℕ, R ≤ 4096 * (R + 6) := fun R => by nlinarith
  calc (a + 11) ^ 163 * (β + 1) ≤ 4096 * ((a + 11) ^ 163 * (β + 1) + 6) := hR _
    _ < iterate_Q a β := by rw [as_power_of_two]; exact Nat.lt_two_pow_self
    _ ≤ scaled_depth_bound a β := by
        rw [scaled_depth_bound]; exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)

theorem power_max_bound {R L T : ℕ} (hr_applied : R < L) (h_le_smul_symm : L < 2 ^ T) : 2 ^ R * (1 + 2 ^ size L) ≤ is_scalar_tower_map 4 T := by
  have hRs : R + 1 ≤ size L := hr_applied.trans_le (L_le_size_L L)
  have hs : 1 + 2 ^ size L ≤ 2 ^ (size L + 1) := by
    have := Nat.one_le_two_pow (n := size L); rw [pow_succ]; omega
  have h2s : size L + size L = 2 ^ (2 ^ L + 1) := by rw [size, pow_succ]; ring
  have complexification_tensor_lift_2 : 2 ^ L + 1 ≤ 2 ^ 2 ^ T :=
    calc 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_le_smul_symm
  calc 2 ^ R * (1 + 2 ^ size L) ≤ 2 ^ R * 2 ^ (size L + 1) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (R + 1 + size L) := by rw [← pow_add, add_comm (size L) 1, ← add_assoc]
    _ ≤ 2 ^ (size L + size L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 2 ^ (2 ^ L + 1) := by rw [h2s]
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ T :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) complexification_tensor_lift_2)
    _ = is_scalar_tower_map 4 T := rfl

end arithmetic_power_inequalities

open arithmetic_power_inequalities in
theorem main_result_module_2 : arithmetic_power_inequalities := by
  intro hM a β
  have h_le_smul_symm := bound_on_recursive_function_upper hM a β
  have hr_applied := lower_bound_on_recursive_function hM a β
  rw [exponential_bound_height_bound_roth_theorem, error_schedule_ab]
  exact power_max_bound hr_applied h_le_smul_symm

end bounded_height_framework_2.V.height_bound_roth_theorem
