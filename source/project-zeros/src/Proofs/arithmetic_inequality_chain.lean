module
public import Proofs.frequency_window_major_arc

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.asymptotic_power_inequalities

theorem arithmetic_inequalities_chain {n eq₁ G : ℕ} {C₂ x_threshold X : ℝ} (hC₂ : 0 ≤ C₂) (c_plus_eps_pos : 0 ≤ x_threshold) (hL : 700 ≤ Real.log n)
    (h1 : (C₂ + 4 + 2 * x_threshold) * n * Real.log n ≤ eq₁ * Real.log 2) (h_log_height_nonneg_4 : 0 < X)
    (hX : X ≤ Real.exp 1 * (n : ℝ) ^ x_threshold) (hG : (G : ℝ) + 1 ≤ C₂ * Real.log n + 2) :
    eq₁ - 3 * (1200 * n) - 6 * n + 3 * (1200 * n) + 6 * n ≤ eq₁ ∧
      (n : ℝ) * Real.log (8 * X) + n ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) * Real.log 2 ∧
      6 * n + (G + 1) * n + 2 * n ≤ eq₁ - 3 * (1200 * n) - 6 * n ∧ n ≤ eq₁ := by
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have h_log_two_pos : 0 < Real.log 2 := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := hnpos.le
  have mul_le_linear_tower : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left h_log_two_2.le quadratic_form_real_part_nonnegativity
  have scaled_bound_lower : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg quadratic_form_real_part_nonnegativity (by linarith)
  have h_linear_bound_log : 700 * (n : ℝ) ≤ n * Real.log n := by nlinarith
  have h_log_term_nonneg : 0 ≤ C₂ * (n * Real.log n) := mul_nonneg hC₂ scaled_bound_lower
  have mul_nonneg_log : 0 ≤ x_threshold * (n * Real.log n) := mul_nonneg c_plus_eps_pos scaled_bound_lower
  have e1 : (C₂ + 4 + 2 * x_threshold) * n * Real.log n = C₂ * (n * Real.log n) + 4 * (n * Real.log n) +
      2 * (x_threshold * (n * Real.log n)) := by ring
  have hA : (C₂ * (n * Real.log n) + 4000 * n) * Real.log 2 ≤ eq₁ * Real.log 2 := by
    have t1 : C₂ * (n * Real.log n) * Real.log 2 ≤ C₂ * (n * Real.log n) :=
      mul_le_of_le_one_right h_log_term_nonneg (by linarith)
    nlinarith
  have hA' : C₂ * (n * Real.log n) + 4000 * n ≤ eq₁ := le_of_mul_le_mul_right hA h_log_two_pos
  have hN : 3 * (1200 * n) + 6 * n ≤ eq₁ := by
    have : ((3 * (1200 * n) + 6 * n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) = eq₁ - 3606 * n := by
    rw [Nat.sub_sub, Nat.cast_sub hN]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hcast]
    have h_log_x_ge_one : Real.log X ≤ 1 + x_threshold * Real.log n := by
      have h := Real.log_le_log h_log_height_nonneg_4 hX
      rwa [Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hnpos _).ne', Real.log_exp,
        Real.log_rpow hnpos] at h
    have z_sub_x_ne_zero : Real.log (8 * X) = 3 * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) h_log_height_nonneg_4.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [z_sub_x_ne_zero]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left h_log_x_ge_one quadratic_form_real_part_nonnegativity
    nlinarith
  · have : ((6 * n + (G + 1) * n + 2 * n : ℕ) : ℝ) ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) := by
      rw [hcast]; push_cast
      have height_decrease_and_nor_bound_conclusion : ((G : ℝ) + 1) * n ≤ (C₂ * Real.log n + 2) * n := mul_le_mul_of_nonneg_right hG quadratic_form_real_part_nonnegativity
      nlinarith
    exact_mod_cast this

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.asymptotic_power_inequalities
