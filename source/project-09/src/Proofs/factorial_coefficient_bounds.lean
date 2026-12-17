import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

namespace second_conjunction_prop

theorem factorial_smul_power_bound {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem one_le_coeff_magnitude_times_power {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (coeff_magnitude_bound n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ coeff_magnitude_bound n := by
    have : 1 ≤ coeff_magnitude_bound n := by
      unfold coeff_magnitude_bound
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end second_conjunction_prop

open second_conjunction_prop in
theorem second_conjunction_prop_proof : second_conjunction_prop := by
  intro coeff_hypothesis h_total_coeff_deg h_intro_last F _ v r n f j B hn hB total_coeff_degree hcoeff m prodLift_x sup_map_matrix hm
  have hA : (1 : ℝ) ≤ (coeff_magnitude_bound n : ℝ) * B ^ n := one_le_coeff_magnitude_times_power hn hB
  refine ⟨?_, fun hna h_log_height_coeff => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((coeff_magnitude_bound n : ℝ) * B ^ n)) ^ (r * power_r_n r n) with h_x_def
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have h_p_divides : ∀ i k, v ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix i k) ≤ x :=
      fun i k => coeff_hypothesis F v r n f j _ hA total_coeff_degree hcoeff _ _
    have det_bound_divisibility := Matrix.det_le h_p_divides
    rw [Fintype.card_fin] at det_bound_divisibility
    refine det_bound_divisibility.trans ((factorial_smul_power_bound hx hm).trans (le_of_eq ?_))
    simp only [h_x_def, height_bound_expression_nonarchimedean_coefficient_bounds, dimension_product_formula]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * power_r_n r n) with h_y_def_2
    have h_polarization : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ h_polarization
    have h_p_divides : ∀ i k, v ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix i k) ≤ y :=
      fun i k => h_total_coeff_deg F v r n f j _ hna h_polarization h_log_height_coeff _ _
    refine (h_intro_last F v m _ y hna hy h_p_divides).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [h_y_def_2, dimension_product_formula, ← pow_mul]
    ring_nf

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
