module

public import Proofs.quadratic_field_height_bounds_5
import Proofs.quadratic_field_height

public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4.collinear_cospherical_decomposition

private lemma cross_ratio_identity_quadratic_field_height_bounds {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (coeff_complex_height_bound : z ≠ c) :
    z = c + (c - b) / (row_update_pair a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have a_le_c : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h_coeff_bound_9 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have reverse_direction : z - c ≠ 0 := sub_ne_zero.mpr coeff_complex_height_bound
  have hw : row_update_pair a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold row_update_pair
    field_simp
    ring
  rw [hw, div_div_cancel₀ h_coeff_bound_9]
  ring

theorem height_bound_under_mobius_transform_quadratic_field_height_bounds_2 : height_bound_triple_transform := by
  intro K _ _ a b c z hab hac hbc coeff_complex_height_bound
  set w := row_update_pair a b c z
  set v := w * ((a - b) / (a - c))
  have boolean_component_weight := ht_mul_le_valuation_height_bounds_5 w ((a - b) / (a - c))
  have hd := ht_div_le (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [ht_one_valuation_height_bounds_5] using ht_sub_le v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := ht_div_le _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [cross_ratio_identity_quadratic_field_height_bounds hab hac hbc coeff_complex_height_bound]
    exact ht_add_le_valuation_height_bounds_5 _ _
  have hab' := ht_sub_le a b
  have a_le_c := ht_sub_le a c
  have h_coeff_bound_9 := ht_sub_le c b
  have ha := height_nonneg_height_reduction_main_theorem a
  have hb := height_nonneg_height_reduction_main_theorem b
  have hc := height_nonneg_height_reduction_main_theorem c
  have nonvanishing_log_representation := Real.log_two_lt_d9
  linarith

end valuation_height_bounds_4.quadratic_field_height_bounds
