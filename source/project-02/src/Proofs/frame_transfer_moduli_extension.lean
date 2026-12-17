import Proofs.field_extension_transcendence

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open IntermediateField derivation_extension_lattice_reduction transcendence_degree_field_constructions

theorem frame_transfer_implies_moduli_extension : moduli_problem_main_implication := by
  intro hK hV h_map_sum g hg Ω F _ _ _ _ hG
  have := hG.def_X
  have := hG.def_X.h_alg_closed
  have height_with_unity_prepended := h_map_sum g hg Ω F hG
  have fiber_product_construction : compatible_field_extension (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    field_iso_preserves_algebraic_structure _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, height_with_unity_prepended.1, ?_,
    discrete_valuation_values_powers hK height_with_unity_prepended.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : compatible_field_extension σ.toAlgHom.toRingHom (j : F →+* F) :=
      field_iso_preserves_algebraic_structure _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j fiber_product_construction hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.def_X.finite_type_integral_finitely_generated
    obtain ⟨D, hD⟩ := hK.def_X.exists_derivation_unit Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.trivial_aut_cond Ω F X (hG.v_rank_eq_g ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ fiber_product_construction X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (galois_invariant_subfield Ω F : Set F) := height_with_unity_prepended.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (galois_invariant_subfield Ω F : Set F) ≤
        (adjoin Ω (galois_invariant_subfield Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
