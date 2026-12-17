module
public import Proofs.rigid_pair_iteration

@[expose] public section

namespace valuation_height_bounds_4

open rigid_pair

theorem height_of_ratio_equals_normalized_log_height : height_of_ratio_eq_normalized := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [diophantine_approximation_height_bounds.ht, normalized_log_height_resultant_iteration, ratio_of_pair, Height.logHeight₁_div_eq_logHeight, hx]

end valuation_height_bounds_4
