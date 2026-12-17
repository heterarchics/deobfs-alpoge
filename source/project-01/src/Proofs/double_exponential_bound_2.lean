import Proofs.ackermann_growth_bounds_7


namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private theorem polynomial_double_exponential_bound (g : ℕ) :
    (2 * (2 * g * g + g + 1) + 3) * (g + 1) + 1 ≤ 2 ^ 2 ^ (g + 2) := by
  have hx : g + 1 ≤ 2 ^ g := g.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have ha : 2 * (2 * g * g + g + 1) + 3 ≤ 11 * 2 ^ g * 2 ^ g := by nlinarith
  have hb : (2 * (2 * g * g + g + 1) + 3) * (g + 1) ≤ 11 * 2 ^ g * 2 ^ g * 2 ^ g :=
    Nat.mul_le_mul ha hx
  have hc : 11 * 2 ^ g * 2 ^ g * 2 ^ g + 1 ≤ 2 ^ (4 * (g + 1)) := by
    have pow_k_eq_16 : 2 ^ (4 * (g + 1)) = 16 * (2 ^ g) ^ 4 := by
      rw [mul_comm, pow_mul, pow_succ]; ring
    rw [pow_k_eq_16]
    generalize 2 ^ g = x at h1 ⊢
    have hy : 1 * 1 * 1 ≤ x * x * x := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
    have h4 : x * x * x ≤ x ^ 4 := by
      rw [show x ^ 4 = x * x * x * x by ring]; exact Nat.le_mul_of_pos_right _ h1
    rw [show 11 * x * x * x = 11 * (x * x * x) by ring]; omega
  have hd : 4 * (g + 1) ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
  calc (2 * (2 * g * g + g + 1) + 3) * (g + 1) + 1 ≤ 2 ^ (4 * (g + 1)) := by omega
    _ ≤ 2 ^ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) hd

private theorem pi_c_squared_bound {g : ℕ} {c S u : ℝ} (hc : 0 < c) (hu : 1 / c ≤ u)
    (hu1 : 1 ≤ u) (hS0 : 0 ≤ S) (hS : S ≤ (1 + 4 / c ^ 2) ^ g) :
    2 * S / (Real.pi * c ^ 2 / 4) ≤ (8 * u ^ 2) ^ (g + 1) := by
  set t := 1 / c with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have htc : t * c = 1 := by rw [ht]; field_simp
  have h4 : 4 / c ^ 2 = 4 * t ^ 2 := by rw [ht]; field_simp
  have htu : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ height_of_finite_family_nonneg.le hu 2
  have hbase : 1 + 4 / c ^ 2 ≤ 8 * u ^ 2 := by rw [h4]; nlinarith
  have hS' : S ≤ (8 * u ^ 2) ^ g := hS.trans (pow_le_pow_left₀ (by positivity) hbase g)
  have hq : 2 * S / (Real.pi * c ^ 2 / 4) ≤ 8 * S * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have he : 8 * S * t ^ 2 * (Real.pi * c ^ 2 / 4) = 2 * S * Real.pi := by
      calc 8 * S * t ^ 2 * (Real.pi * c ^ 2 / 4) = 2 * S * Real.pi * (t * c) ^ 2 := by ring
        _ = 2 * S * Real.pi := by rw [htc]; ring
    rw [he]; nlinarith [Real.pi_gt_three]
  calc 2 * S / (Real.pi * c ^ 2 / 4) ≤ 8 * S * t ^ 2 := hq
    _ ≤ 8 * (8 * u ^ 2) ^ g * u ^ 2 := by gcongr
    _ = (8 * u ^ 2) ^ (g + 1) := by ring

theorem second_bound_implies_opaque_le : second_bound_implies_ackermann_le := by
  intro h_intro_106 h_g_2 h_g_intro g
  set E := 2 * g * g + g + 1
  set c := capped_threshold_value g
  have ideal_restriction_norm_bound : 1 / (2 : ℝ) ^ E ≤ c := h_g_2 g
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) ideal_restriction_norm_bound
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  have hu : 1 / c ≤ (2 : ℝ) ^ E := (one_div_le hc0 (by positivity)).mpr ideal_restriction_norm_bound
  have hS0 : 0 ≤ theta_series_sum_height_discriminant_degree_bounds g c := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hq := pi_c_squared_bound hc0 hu (one_le_pow₀ (by norm_num)) hS0
    (h_g_intro g c hc0 hc1)
  have h_floor_le : ⌊2 * theta_series_sum_height_discriminant_degree_bounds g c / (Real.pi * c ^ 2 / 4)⌋₊ ≤
      (8 * (2 ^ E) ^ 2) ^ (g + 1) := Nat.floor_le_of_le (by push_cast; exact hq)
  have hN : (8 * (2 ^ E) ^ 2) ^ (g + 1) = 2 ^ ((2 * E + 3) * (g + 1)) := by
    rw [pow_mul]; congr 1; ring
  have h2 : 2 ^ 1 ≤ 2 ^ ((2 * E + 3) * (g + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  unfold theta_bound_formula shifted_ackermann
  calc ⌊2 * theta_series_sum_height_discriminant_degree_bounds g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2
      ≤ 2 ^ ((2 * E + 3) * (g + 1)) + 2 := by omega
    _ ≤ 2 ^ ((2 * E + 3) * (g + 1) + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
      Nat.pow_le_pow_right (by norm_num) (polynomial_double_exponential_bound g)
    _ ≤ ack 4 (g + 5) := h_intro_106 g

end bounded_height_framework_2.gaussian_theta_transformations

