module
public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

theorem height_nonnegativity : height_nonnegativity_valuation_height_bounds_5 := fun _ _ _ x =>
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end valuation_height_bounds_4
