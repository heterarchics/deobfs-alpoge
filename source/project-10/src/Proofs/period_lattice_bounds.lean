module
public import Proofs.l_function_height_bounds_2
public import Proofs.frobenius_trace_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem imaginary_period_pair_positive (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem period_lower_bound_valuation_height_bounds_5_2 (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : period_pair_matches_invariants W L) (hS : 0 < curve_invariant_max_norm W) :
    0 < period_lattice_covolume L ∧ (period_lattice_covolume L)⁻¹ ≤ 2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ) := by
  have h := lattice_min_bound_by_height_valuation_height_bounds_5_3 W L hL
  have hpos : 0 < curve_invariant_max_norm W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have ideal_restriction_norm_bound : 0 < (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have ha_applied : 0 < period_lattice_covolume L := ideal_restriction_norm_bound.trans_le h
  refine ⟨ha_applied, ?_⟩
  rw [inv_le_comm₀ ha_applied (by positivity)]
  calc (2 * curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (curve_invariant_max_norm W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_lattice_covolume L := h

private theorem log_two_M_le_one_plus_log_M (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) omega1_relation.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem l_function_denominator_bound_valuation_height_bounds_5_3 (h_coeff_bound_6 : l_function_coefficient_existence) (h_main_path_c : coefficient_sum_bound_valuation_height_bounds_5) : l_function_denominator_bound_valuation_height_bounds_5_2 := by
  intro W L M f ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : hecke_recurrence W a := main_result_56 W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨c, hc1, hcle, hper⟩ := h_coeff_bound_6 W L M f a hΔ hL hM ha hf
  have imaginary_part_inequality : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_obtain_mid⟩ := period_lfunction_inequality_valuation_height_bounds_5_2 M f a c L hM hc1 imaginary_part_inequality hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := imaginary_period_pair_positive W hΔ
  obtain ⟨ha_applied, hinv⟩ := period_lower_bound_valuation_height_bounds_5_2 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_log_nonneg_2 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have norm_inv_two_complex_le_one : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have h_log_two_nonneg : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact log_two_M_le_one_plus_log_M M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : peterson_norm_squared f ≤ 10 * M * (1 + log M) ^ 4 :=
    h_main_path_c M f a hM hf (main_result_c_2 W a ha)
  have hP0 : 0 ≤ peterson_norm_squared f := by
    unfold peterson_norm_squared
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_integral_nonpos : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha_applied]
    exact h_obtain_mid
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f * (period_lattice_covolume L)⁻¹ := h_integral_nonpos
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end valuation_height_bounds_4
