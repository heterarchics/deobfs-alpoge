module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

theorem main_result_114 : log_bound_integer_exponent := by
  intro s x R hs hs1 hx hR
  have hL : Real.log s < 0 := Real.log_neg hs hs1
  set y := Real.log x / Real.log s with hy
  have hyR : |y| ≤ R := by
    rw [hy, abs_div, div_le_iff₀ (abs_pos.mpr hL.ne)]
    exact hR
  have hfl := Int.floor_le y
  have hlt := Int.lt_floor_add_one y
  have house_pow_le_pow_house : 0 < s ^ (-⌊y⌋) := zpow_pos hs _
  have nonvanishing_log_representation : Real.log (x * s ^ (-⌊y⌋)) = Real.log x - ⌊y⌋ * Real.log s := by
    rw [Real.log_mul hx.ne' house_pow_le_pow_house.ne', Real.log_zpow]
    push_cast
    ring
  have hxy : Real.log x = y * Real.log s := by
    rw [hy, div_mul_cancel₀ _ hL.ne]
  refine ⟨⌊y⌋, ?_, ?_, ?_⟩
  · rw [abs_le] at hyR ⊢
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact_mod_cast hfl.trans hyR.2
  · rw [← Real.log_le_log_iff hs (mul_pos hx house_pow_le_pow_house), nonvanishing_log_representation, hxy]
    nlinarith
  · rw [← Real.log_nonpos_iff (mul_pos hx house_pow_le_pow_house).le, nonvanishing_log_representation, hxy]
    nlinarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
