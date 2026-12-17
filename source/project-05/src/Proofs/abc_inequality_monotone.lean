module

public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem abc_inequality_monotone_in_K : monotone_in_K_valuation_height_bounds_5 := by
  intro ε K K' hK h a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans (mul_le_mul_of_nonneg_right hK (by positivity))

end valuation_height_bounds_4
