module
public import Proofs.bezout_quotient_lifting
public import Proofs.tree_node_property_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main

theorem reduction_implication_derivation_height_main_3 : bezout_ideal_quotient_lifting := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, h_psi_prop_5, hT₁, hφ₁, hX₁⟩ := X.existence_of_equivalent_reduced_system hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, h_one_le_rho, hφ, h0, hΛ, hmo⟩ := X₁.tree_node_property_transfer hF h_psi_prop_5 hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, h_one_le_rho, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end valuation_height_bounds_3.derivation_height_main
