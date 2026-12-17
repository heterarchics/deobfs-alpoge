module
public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Height Module diophantine_approximation_height_bounds

theorem height_triangle_inequality_valuation_height_bounds_5_3 : height_triangle_inequality_valuation_height_bounds_5_2 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast Module.finrank_pos
  have hsub := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at hsub
  calc ht (x - y)
    _ ≤ (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F := by
        unfold ht; gcongr
    _ = ht x + ht y + Real.log 2 := by
        unfold ht; field_simp; ring

end valuation_height_bounds_4
