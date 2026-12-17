import Proofs.etale_point_height_bound

namespace bounded_height_framework.field_jacobian_criterion_main.tower_growth_bounds
open bounded_height_framework.One bounded_height_framework.V.four_distinct_indices

theorem lower_bound_on_function_tower_growth_bounds_2 (d : ℕ) : 6 ≤ degree_factorial_bound d := by
  unfold degree_factorial_bound
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

theorem sixteen_d_sq_lower_bound_degree_factorial (d : ℕ) : 16 * d ^ 2 ≤ degree_factorial_bound d := by
  unfold degree_factorial_bound
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma upper_bound_tower_growth_bounds_2 (d : ℕ) : degree_factorial_bound d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold degree_factorial_bound
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma linear_exp_dominance (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have z_sub_x_ne_zero : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have pow_k_eq_16 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at z_sub_x_ne_zero; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma max_bound_pair (d L : ℕ) :
    max (2 ^ 2 ^ L) (degree_factorial_bound d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (upper_bound_tower_growth_bounds_2 d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := linear_exp_dominance d L
    omega

theorem bound_on_auxiliary_function_tower_growth_bounds_2 (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ tower_level_computation d n L ∧ 4 * (n + 2) * degree_factorial_bound d ≤
        tower_level_computation d n L := by
  have hC := lower_bound_on_function_tower_growth_bounds_2 d
  unfold tower_level_computation threshold_parameter
  have hA : degree_factorial_bound d ≤ (degree_factorial_bound d ^ 3 + 1) ^ 3 :=
    calc degree_factorial_bound d ≤ degree_factorial_bound d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ degree_factorial_bound d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (degree_factorial_bound d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (degree_factorial_bound d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (degree_factorial_bound d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * degree_factorial_bound d ≤ 10 ^ 12 * degree_factorial_bound d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * degree_factorial_bound d)]
      _ ≤ 10 ^ 12 * (degree_factorial_bound d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

theorem double_max_exp_bound (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (degree_factorial_bound d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := max_bound_pair d L
  generalize max (2 ^ 2 ^ L) (degree_factorial_bound d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem tower_bound_by_auxiliary (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) (d n L : ℕ) :
    step_three d 3 (max (2 ^ 2 ^ L) (degree_factorial_bound d)) ≤ 2 ^ 2 ^ tower_level_computation d n L := by
  have h_pos_zero_two : step_three d 3 (max (2 ^ 2 ^ L) (degree_factorial_bound d)) =
      (tower_growth_function_number_field_approximation_and_witt_vectors d)^[9 ^ 3] (max (2 ^ 2 ^ L) (degree_factorial_bound d)) := rfl
  have is_match_at := (f_is_additive d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (degree_factorial_bound d))
  rw [← h_pos_zero_two] at is_match_at
  have hS := (bound_on_auxiliary_function_tower_growth_bounds_2 d n L).1
  obtain ⟨hg, hB⟩ := max_bound_pair d L
  have d_le_b : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize step_three d 3 (max (2 ^ 2 ^ L) (degree_factorial_bound d)) = v at is_match_at ⊢
  generalize max (2 ^ 2 ^ L) (degree_factorial_bound d) = g at hg is_match_at
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB d_le_b
  generalize tower_level_computation d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at is_match_at
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have h_lt_two_pow : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have h_length_bound_4 : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have exp_nilpotent_intertiner : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_length_bound_4
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := is_match_at
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

theorem linear_exp_bound (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma product_le_power (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem scaled_bound_tower {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := product_le_power Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2

theorem M_le_tower (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _

end bounded_height_framework.field_jacobian_criterion_main.tower_growth_bounds
