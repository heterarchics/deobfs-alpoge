module
public import Proofs.conditional_transcendence_2

@[expose] public section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

theorem main_result_76 : conditional_implication_for_derivation_valuation := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, h_stabilizer_3, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (h_stabilizer_3 g hg)), False.elim⟩).1

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
