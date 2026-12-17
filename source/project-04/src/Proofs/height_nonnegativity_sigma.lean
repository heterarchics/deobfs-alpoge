module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

theorem height_nonnegativity_holds_sigma_four_decomposition : height_nonnegativity_sigma_four_decomposition := fun _ _ _ =>
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
