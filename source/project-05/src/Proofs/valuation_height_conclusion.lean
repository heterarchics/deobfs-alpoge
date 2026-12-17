module

public import Proofs.density_bound_content_one

@[expose] public section

namespace valuation_height_bounds_4

theorem final_conclusion_proof_valuation_height_bounds_5 : final_conclusion_proposition := by
  intro h_intro_var_2 htail n F hF k hk
  exact h_intro_var_2 n F k hk (htail n F hF)

end valuation_height_bounds_4
