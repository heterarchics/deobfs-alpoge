module
public import Proofs.reduction_torsion_bound

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField

theorem theorem_holds_valuation_height_bounds_5 : combined_reduction_torsion_implication := by
  intro h_intro_param_7 h_bounded_2 F _ _ W p K hΔ hp h_pow_le_pow_7 hK ball_nonzero
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (j_invariant_variant W)
  · exact h_intro_param_7 F W p K hΔ hp h_pow_le_pow_7 hK h ball_nonzero
  · push Not at h
    exact h_bounded_2 F W p K hΔ hp h_pow_le_pow_7 hK h ball_nonzero

end valuation_height_bounds_4
