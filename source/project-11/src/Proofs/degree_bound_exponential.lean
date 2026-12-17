import Proofs.empty_module_14

namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework

private lemma euler_phi_lower_upper_bounds {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ linear_index j ∧ linear_index j + 2 ≤ 4 * j ∧ j ≤ linear_index j := by
  unfold linear_index; omega

private lemma linear_bound_by_exponential_diophantine_complexity_bounds (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

private lemma eta_l_combined_bound (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤ 2 ^
        (3 * L + 16) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have := linear_bound_by_exponential_diophantine_complexity_bounds L
    rw [pow_add] at this ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

private lemma iterated_exponential_bound_multivariable_degree_bounds (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    weighted_degree_support.bound_r_m_N 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold weighted_degree_support.bound_r_m_N
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have eval_rename_sum_inr_eq_aeval_map : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) := by
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← eval_rename_sum_inr_eq_aeval_map]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) * (2 ^ (3 * L + 17)) ^
          (2 * 2 ^ L) := by
        gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)

theorem degree_bound_main_result : size_exponential_bound := by
  intro j hj
  obtain ⟨reduction_coordinate_height_dichotomy, h4, h_s_lt_j_plus_l⟩ := euler_phi_lower_upper_bounds hj
  have hN := eta_l_combined_bound (linear_index j)
  have hs : size j = (600 * j + 2) ^ 3 * (2 * (10 * (40 * (2 ^ linear_index j + 1) ^ 2) *
      (2 * linear_index j + 5)) +
      77 * (40 * (2 ^ linear_index j + 1) ^ 2) + 1) + 4 * weighted_degree_support.bound_r_m_N 2 (2 ^ linear_index j)
      (2 * (10 * (40 * (2 ^ linear_index j + 1) ^ 2) * (2 * linear_index j + 5)) + 77 *
          (40 * (2 ^ linear_index j + 1) ^ 2)) + 2 :=
    rfl
  rw [hs, show depth j = 2 ^ linear_index j from rfl]
  generalize 2 * (10 * (40 * (2 ^ linear_index j + 1) ^ 2) * (2 * linear_index j + 5)) +
    77 * (40 * (2 ^ linear_index j + 1) ^ 2) = N at hN ⊢
  generalize linear_index j = L at *
  have hκ := iterated_exponential_bound_multivariable_degree_bounds L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h_exp_growth : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have h_theta_3 : 6 * d ≤ L * d := Nat.mul_le_mul_right d reduction_coordinate_height_dichotomy
    have mul_le_mul_right_bound : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have h_j_bound_2 : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
        have h : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have spectrum_map_composition_2 : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have eval_rename_sum_inr_eq_aeval_map : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) = 8 * 2 ^
      ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
