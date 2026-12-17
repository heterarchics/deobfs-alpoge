module
public import Proofs.composite_bound_functions

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem period_lattice_positive_discriminant (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have reduction_coordinate_height_dichotomy : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have four_element_fin_vector : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have main_result_61 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm reduction_coordinate_height_dichotomy (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [four_element_fin_vector, main_result_61, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h_1728_ne_zero : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h_1728_ne_zero] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem log_sq_bound_by_power_valuation_height_bounds_5_2 (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have two_dvd_m : (0 : ℝ) ≤ 2 * M := by positivity
  have h_log_nonneg_10 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div two_dvd_m (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ h_log_nonneg_10 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast two_dvd_m]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem log_bound_via_power (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have pow_k_eq_16 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := log_sq_bound_by_power_valuation_height_bounds_5_2 _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [pow_k_eq_16]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem period_pair_inverse_bound (hA : lattice_min_bound_by_height_valuation_height_bounds_5_2) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : period_pair_matches_invariants W L) (hS : 0 < curve_invariant_max_norm W) :
    0 < period_lattice_covolume L ∧ (period_lattice_covolume L)⁻¹ ≤ 2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < curve_invariant_max_norm W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have ideal_restriction_norm_bound : 0 < (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have ha_applied : 0 < period_lattice_covolume L := ideal_restriction_norm_bound.trans_le h
  refine ⟨ha_applied, ?_⟩
  rw [inv_le_comm₀ ha_applied (by positivity)]
  calc (2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_lattice_covolume L := h

theorem lattice_existence_to_lfunction_bound_valuation_height_bounds_5_2 : lattice_existence_to_lfunction_bound_valuation_height_bounds_5_3 := by
  intro c P delta_mul_integral hCoeff h_coeff_bound_6 algebraic_input h_main_path_c h_change_vars n W L M f ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_det_eq_6
  set a := (W.baseChange ℚ).LFunction
  have ha : hecke_recurrence W a := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨c', hc1, hcle, hper⟩ := h_coeff_bound_6 W L M f a hΔ hL hM ha hf
  have imaginary_part_inequality : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_obtain_mid⟩ := algebraic_input M f a c' L hM hc1 imaginary_part_inequality hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := period_lattice_positive_discriminant W hΔ
  obtain ⟨ha_applied, hinv⟩ := period_pair_inverse_bound h_change_vars _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have m_pos_x : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have norm_inv_two_complex_le_one : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_bound_via_power n M hM) (sq_nonneg _)
  have exp_nilpotent_intertiner : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [h_det_eq_6]
    push_cast
    field_simp
    ring
  have hP : peterson_norm_squared f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := h_main_path_c (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [exp_nilpotent_intertiner] at h
  have hP0 : 0 ≤ peterson_norm_squared f := by
    unfold peterson_norm_squared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have katz_pos_rpow : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add m_pos_x]; ring_nf
  have h_integral_nonpos : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha_applied]
    exact h_obtain_mid
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := h_integral_nonpos
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [katz_pos_rpow]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold polynomial_cusp_bound
      push_cast
      ring

end valuation_height_bounds_4
