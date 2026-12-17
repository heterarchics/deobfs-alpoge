import Proofs.growth_bound_witness_existence

namespace bounded_height_framework.E.flat_approximation_data
open bounded_height_framework.E

theorem combinatorial_bound_2000 (n : ℕ) : exists_group_bounded_array 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : threshold_max_approximation_framework 2000 n ≤ 2001 * A := by
    unfold threshold_max_approximation_framework
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have h_power_inequality : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have a_pow_le_a_pow : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have c_coeff : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at a_pow_le_a_pow
  rw [pow_zero] at c_coeff
  have hb : exponent_bound_approximation_framework 2000 n ≤ 2023 * A ^ 11 := by
    unfold exponent_bound_approximation_framework
    omega
  have hc : power_of_two_bound_approximation_framework n = 1729 * A := by unfold power_of_two_bound_approximation_framework; rw [hA]
  have hbc : exponent_bound_approximation_framework 2000 n * power_of_two_bound_approximation_framework n ≤ 3497767 * A ^ 12 := by
    calc exponent_bound_approximation_framework 2000 n * power_of_two_bound_approximation_framework n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have h_pow_le_pow_2 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have h_pow_le_7 : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have ad_grade_one_times_grade_two_is_zero : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at h_pow_le_pow_2
  rw [pow_zero] at ad_grade_one_times_grade_two_is_zero
  have hC : composite_bound_approximation_framework 2000 n ≤ 3497767 * A ^ 12 := by
    unfold composite_bound_approximation_framework
    exact max_le hbc (by omega)
  have hK : expanded_bound 2000 n ≤ 7016064 * A ^ 12 := by
    unfold expanded_bound
    omega
  have hK2 : expanded_bound 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc expanded_bound 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : threshold_max_approximation_framework 2000 n + 1 ≤ 2002 * A := by omega
  have m_ge_three : (threshold_max_approximation_framework 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (threshold_max_approximation_framework 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have h_power_le : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have h_pow_mono : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have h_pow_le_4 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have h_pow_le_5 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at h_power_le
  rw [pow_zero] at h_pow_le_5
  unfold exists_group_bounded_array
  norm_num at hK2 m_ge_three ⊢
  omega

theorem growth_bound_prop_holds : growth_bound_prop_approximation_framework := by
  intro n m hnm
  unfold SubmoduleExpression tower_double_exp_approximation_framework
  have h2 : 2 * exists_group_bounded_array 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := combinatorial_bound_2000 n
    calc 2 * exists_group_bounded_array 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ exists_group_bounded_array 2000 n ≤ 4 ^ exists_group_bounded_array 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * exists_group_bounded_array 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2

end bounded_height_framework.E.flat_approximation_data
