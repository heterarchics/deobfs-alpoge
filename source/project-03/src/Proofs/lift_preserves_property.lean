module
public import Proofs.schwarz_lemma_heights
public import Proofs.transpose_matrix_centralizer
public import Proofs.height_iterate_bounds
public import Proofs.valuation_subring_closure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler

private theorem private_main_implication_chain : main_implication_chain_heights_valuations_kahler_4 := by
  intro h_intro_vars h_16 h_extra_63 hV _ G G' h_inj_result h_mem_5 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, h_intro_99, hint⟩ :=
    h_16 hV (h_intro_vars hV) G G' h_inj_result h_mem_5 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, h_intro_99, fun w L hw w_omega_bound hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw w_omega_bound
  exact h_extra_63 F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem lift_preserves_property_3 : lift_preserves_property_heights_valuations_kahler :=
  private_main_implication_chain dual_uniqueness_implies_basis_vanishing lift_implies_bounded_height_main
    coefficient_integrality_property_heights_valuations_kahler_2

end valuation_height_bounds_3.heights_valuations_kahler
