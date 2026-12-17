module
public import Proofs.derivative_height_conjectures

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

private theorem period_pair_inverse_bound (hA : lattice_min_bound_by_height_valuation_height_bounds_5_2) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : period_pair_matches_invariants W L) (hS : 0 < curve_invariant_max_norm W) :
    0 < period_lattice_covolume L ∧ (period_lattice_covolume L)⁻¹ ≤ 2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have ideal_restriction_norm_bound : 0 < (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have ha_applied : 0 < period_lattice_covolume L := ideal_restriction_norm_bound.trans_le h
  refine ⟨ha_applied, ?_⟩
  rw [inv_le_comm₀ ha_applied (by positivity)]
  calc (2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_lattice_covolume L := h

theorem coefficient_bound_implication_chain_holds : coefficient_bound_implication_chain := by
  intro delta_mul_integral hCoeff h_coeff_bound_6 algebraic_input h_main_path_c h_change_vars δ hδ
  obtain ⟨bounded_degree_nonvanishing, index_membership⟩ := h_coeff_bound_6
  obtain ⟨computable_function_closure_3, h_aeval_eq⟩ := h_main_path_c (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (bounded_degree_nonvanishing ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max computable_function_closure_3 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : hecke_recurrence W a := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨c, hc1, hcle, hper⟩ := index_membership W L M f a hΔ hL hM ha hf
  have imaginary_part_inequality : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_obtain_mid⟩ := algebraic_input M f a c L hM hc1 imaginary_part_inequality hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := period_lattice_positive_discriminant W hΔ
  obtain ⟨ha_applied, hinv⟩ := period_pair_inverse_bound h_change_vars _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have m_pos_x : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have norm_inv_two_complex_le_one : (c : ℝ) ^ 2 ≤ bounded_degree_nonvanishing ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (bounded_degree_nonvanishing * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = bounded_degree_nonvanishing ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_sq_bound_by_power_valuation_height_bounds_5_2 δ hδ M hM) (sq_nonneg _)
  have hP : peterson_norm_squared f ≤ max computable_function_closure_3 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (h_aeval_eq M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ peterson_norm_squared f := by
    unfold peterson_norm_squared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have katz_pos_rpow : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add m_pos_x]; ring_nf
  have h_integral_nonpos : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha_applied]
    exact h_obtain_mid
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := h_integral_nonpos
    _ ≤ 4 * π ^ 2 * (bounded_degree_nonvanishing ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max computable_function_closure_3 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (bounded_degree_nonvanishing ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max computable_function_closure_3 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [katz_pos_rpow]

end valuation_height_bounds_4
