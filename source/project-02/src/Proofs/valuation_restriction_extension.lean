import Proofs.schneider_transcendence_height
import Proofs.hensel_lifting_valuation
import Proofs.ring_hom_injectivity

noncomputable section

open Polynomial bounded_height_framework.V

namespace bounded_height_framework.schneider_transcendence_height.valuation_restriction_and_hensel_lifting

def preimage_indices {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : pointed_stalk_hom K E) : pointed_stalk_hom F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem valuation_restriction_eval {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : pointed_stalk_hom K E) (x : F) :
    (preimage_indices ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [val_agrees_with_phi_height_bound_roth_theorem_2 z h, val_agrees_with_phi_height_bound_roth_theorem_2 (preimage_indices ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (preimage_indices ι z).A := h
    simp only [pointed_stalk_hom.val, h, h', dite_false]

theorem valuation_restriction_preserves_property_valuation_restriction_and_hensel_lifting {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : pointed_stalk_hom K E)
    (hz : dominates_or_invertible z) : dominates_or_invertible (preimage_indices ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [valuation_restriction_eval, map_inv₀, h']

end bounded_height_framework.schneider_transcendence_height.valuation_restriction_and_hensel_lifting

namespace bounded_height_framework.schneider_transcendence_height

theorem valuation_extension_from_minimal_polynomial : valuation_extension_from_minpoly := by
  intro F E _ _ _ _ r t θ P t₀ lattice_height_bound_2 ht hgen hP hirr hθ bounded_integral_power_and_root h_valuation_prop_3
  obtain ⟨K, _, _, z, ψ, hz, h_psi_injective_2, hψ, complete_subfield_norm_equality⟩ := valuation_restriction_and_hensel_lifting.sub_fin_succ E r t₀
  obtain ⟨ρ, h_rho_eval_nonzero, hρ, h_scaled_variance⟩ := complete_subfield_norm_equality P lattice_height_bound_2 hP bounded_integral_power_and_root h_valuation_prop_3
  obtain ⟨ι, residue_map_compat_2, iota_algebra_map⟩ := valuation_restriction_and_hensel_lifting.alg_indep_field_embedding_extension r t θ P ψ h_psi_injective_2 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨valuation_restriction_and_hensel_lifting.preimage_indices ι z, valuation_restriction_and_hensel_lifting.valuation_restriction_preserves_property_valuation_restriction_and_hensel_lifting ι z hz,
    show ι θ ∈ z.A from residue_map_compat_2 ▸ h_rho_eval_nonzero, ?_, fun i => ⟨show ι (t i) ∈ z.A from (iota_algebra_map i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [valuation_restriction_and_hensel_lifting.valuation_restriction_eval, residue_map_compat_2, h_scaled_variance]
  · rw [valuation_restriction_and_hensel_lifting.valuation_restriction_eval, iota_algebra_map, (hψ _).2, MvPolynomial.eval_X]

end bounded_height_framework.schneider_transcendence_height
