import Proofs.degree_bound_constants

namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open D E

private theorem counting_upper_bound_counting_degree_bounds {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : heights_valuations_kahler.final_degree_threshold a N ≤ 110 *
    (a ^ 2 * N ^ 4) := by
  unfold heights_valuations_kahler.final_degree_threshold heights_valuations_kahler.expanded_degree_bound heights_valuations_kahler.eight_a_n_squared
  have hs : 2 * a * (N - 1) ≤ 2 * a * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
  have hA : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have h1 : 2 * (a ^ 2 * N ^ 3) ≤ a ^ 2 * N ^ 4 :=
    calc 2 * (a ^ 2 * N ^ 3) ≤ N * (a ^ 2 * N ^ 3) := Nat.mul_le_mul_right _ hN
      _ = a ^ 2 * N ^ 4 := by ring
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have h2 : 4 * (a * N ^ 2) ≤ a ^ 2 * N ^ 4 :=
    calc 4 * (a * N ^ 2) ≤ N ^ 2 * (a ^ 2 * N ^ 2) := Nat.mul_le_mul hN2 (Nat.mul_le_mul_right _ hA)
      _ = a ^ 2 * N ^ 4 := by ring
  have h3 : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero N)
  have h4 : 1 ≤ a * N ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

private theorem counting_plus_two_bound {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    100 * (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d + 2) ≤ (15 * a * N * d) ^ 4 := by
  have hP := counting_upper_bound_counting_degree_bounds ha hN
  unfold heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization
  have e1 : 2 * (d + 1) * heights_valuations_kahler.final_degree_threshold a N ≤ 4 * d * (110 * (a ^ 2 * N ^ 4)) :=
      Nat.mul_le_mul (by omega) hP
  have e2 : 1 ≤ d * (a ^ 2 * N ^ 4) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : d * (a ^ 2 * N ^ 4) ≤ d ^ 4 * (a ^ 4 * N ^ 4) :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by norm_num)))
  nlinarith

private theorem witt_vector_count_upper (k : ℕ) : number_field_height_witt.combined_degree_bound_number_field_height_witt k ≤ 5120 * (k + 2) ^ 9 := by
  unfold number_field_height_witt.combined_degree_bound_number_field_height_witt number_field_height_witt.mixed_degree_bound_number_field_height_witt
      number_field_height_witt.quintic_degree_bound_number_field_height_witt number_field_height_witt.cubic_degree_bound_number_field_height_witt
  have h1 : (k + 1) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (k + 2) ^ 5 ≤ (k + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (k + 1) ^ 3 ≤ (k + 2) ^ 7 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3)
      ≤ 32 * (k + 2) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 7 +
          16 * (k + 2) ^ 7) := by
        gcongr
    _ = 5120 * (k + 2) ^ 9 := by ring

private theorem witt_vector_count_lower (k : ℕ) : 512 * (k + 1) ≤ number_field_height_witt.combined_degree_bound_number_field_height_witt k := by
  unfold number_field_height_witt.combined_degree_bound_number_field_height_witt number_field_height_witt.mixed_degree_bound_number_field_height_witt
      number_field_height_witt.quintic_degree_bound_number_field_height_witt number_field_height_witt.cubic_degree_bound_number_field_height_witt
  have h1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h2 : 16 ≤ 128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3 := by
    have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc 512 * (k + 1) ≤ 32 * (k + 1) ^ 2 * 16 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem degree_bound_main_result : size_exponential_bound := by
  intro a N d ha hN hd
  have hk := counting_plus_two_bound ha hN hd
  have h5 := five_d_le_total_degree_bound a N d
  unfold degree_bound_function_definition
  have hs := witt_vector_count_upper (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d)
  have hl := witt_vector_count_lower (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d)
  generalize number_field_height_witt.combined_degree_bound_number_field_height_witt (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d) = s at hs hl ⊢
  generalize heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d = k at hk h5 hs hl
  generalize 15 * a * N * d = X at hk ⊢
  have hX : 10 * s ≤ X ^ 36 := by
    have e : (100 * (k + 2)) ^ 9 ≤ (X ^ 4) ^ 9 := Nat.pow_le_pow_left hk 9
    calc 10 * s ≤ 10 * (5120 * (k + 2) ^ 9) := Nat.mul_le_mul_left _ hs
      _ = 51200 * (k + 2) ^ 9 := by ring
      _ ≤ 100 ^ 9 * (k + 2) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (100 * (k + 2)) ^ 9 := by ring
      _ ≤ (X ^ 4) ^ 9 := e
      _ = X ^ 36 := by ring
  have hs1 : 1 ≤ s := by omega
  have z_sub_x_ne_zero : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) s
  unfold witt_vector_weight_filtrations.large_threshold_bounds_group
  refine ⟨by omega, by omega, ?_⟩
  have e : (10 * s) ^ 8 ≤ (X ^ 36) ^ 8 := Nat.pow_le_pow_left hX 8
  calc 2 * (1000 * s ^ 8) + 2 ≤ 10 ^ 8 * s ^ 8 := by omega
    _ = (10 * s) ^ 8 := by ring
    _ ≤ (X ^ 36) ^ 8 := e
    _ = X ^ 288 := by ring

end multivariate_polynomial_homogeneous.counting_degree_bounds
