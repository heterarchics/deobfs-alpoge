import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework_2.F

lemma iterate_norm_bound_large (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖complex_harmonic_transform X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖complex_harmonic_transform X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold complex_harmonic_transform
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma iterate_norm_bound_small (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖complex_harmonic_transform Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖complex_harmonic_transform Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold complex_harmonic_transform
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have log_height_nonneg_5 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma iterate_norm_product_bound (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖complex_harmonic_transform^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have pow_k_eq_16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using iterate_norm_bound_large X (by linarith)
  | succ m ih =>
    intro hm
    have decay_bounds := ih (by omega)
    set Y := complex_harmonic_transform^[m + 1] X with h_y_def_4
    have house_pow_le_pow_house : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h_pos_x : 0 < ‖X‖ := by linarith
    have log_height_nonneg_5 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have h_im_symm : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have reduce_polynomial_identity_to_S : complex_harmonic_transform^[m + 1 + 1] X = complex_harmonic_transform Y := by
      rw [Function.iterate_succ_apply']
    rw [reduce_polynomial_identity_to_S]
    have := iterate_norm_bound_small Y h_im_symm
    calc ‖complex_harmonic_transform Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem iterate_escape_bound_holds : iterate_escape_bound := by
  intro d z i j hij h_j_def h_det_norm_lower_bound
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := complex_harmonic_transform^[i] z with h_ratio_quantity_eq
  have hb := iterate_norm_product_bound d X h_det_norm_lower_bound m hm
  have pow_k_eq_16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have house_pow_le_pow_house : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have h_pos_x : 0 < ‖X‖ := by linarith
  have log_height_nonneg_5 : 0 ≤ ‖complex_harmonic_transform^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end bounded_height_framework_2.F
