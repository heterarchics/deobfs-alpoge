import Proofs.ackermann_growth_bounds_7

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private lemma tower_bound_by_double_exponential (g : ℕ) : mahler_measure_bound_height_discriminant_degree_bounds g ≤ (2 : ℝ) ^ (g * g) := by
  unfold mahler_measure_bound_height_discriminant_degree_bounds
  calc (4 / 3 : ℝ) ^ (g * (g - 1) / 2) ≤ (2 : ℝ) ^ (g * (g - 1) / 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (2 : ℝ) ^ (g * g) := by
        apply pow_le_pow_right₀ (by norm_num)
        calc g * (g - 1) / 2 ≤ g * (g - 1) := Nat.div_le_self _ _
          _ ≤ g * g := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private lemma factorial_plus_one_bound (g : ℕ) : g.factorial * g + 1 ≤ 2 ^ (g * g + g + 1) := by
  have hfac : g.factorial ≤ 2 ^ (g * g) :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (g * g) := by rw [← pow_mul]
  have hg : g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
  have hpos : 1 ≤ 2 ^ (g * g + g) := Nat.one_le_two_pow
  calc g.factorial * g + 1 ≤ 2 ^ (g * g) * 2 ^ g + 2 ^ (g * g + g) :=
        Nat.add_le_add (Nat.mul_le_mul hfac hg) hpos
    _ = 2 ^ (g * g + g + 1) := by rw [← pow_add, pow_succ]; ring

theorem opaque_lower_bound_main_result : lower_bound_on_opaque_function_gaussian_theta_transformations := by
  intro g
  unfold capped_threshold_value
  apply le_min
  · unfold scaled_bound_from_C
    have h2 : ((g.factorial * g + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (g * g + g + 1) := by
      exact_mod_cast factorial_plus_one_bound g
    push_cast at h2
    apply one_div_le_one_div_of_le
      (mul_pos (by unfold mahler_measure_bound_height_discriminant_degree_bounds; positivity) (by positivity))
    calc mahler_measure_bound_height_discriminant_degree_bounds g * ((g.factorial : ℝ) * g + 1)
        ≤ (2 : ℝ) ^ (g * g) * (2 : ℝ) ^ (g * g + g + 1) :=
          mul_le_mul (tower_bound_by_double_exponential g) h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * g * g + g + 1) := by rw [← pow_add]; congr 1; ring
  · rw [one_div_le_one_div (by positivity) (by norm_num)]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (2 * g * g + g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

end bounded_height_framework_2.gaussian_theta_transformations

