module
public import Proofs.power_divisibility_squarefree

public section

namespace valuation_height_bounds_4

theorem prop_chain_1_holds : separable_polynomial_chain_three_implies_four := by
  intro h_intro_var_2 h_tail htail f hf k hk
  exact (h_tail f).2 k (by omega) (h_intro_var_2 1 _ k hk ((h_tail f).1 (htail f hf)))

end valuation_height_bounds_4
