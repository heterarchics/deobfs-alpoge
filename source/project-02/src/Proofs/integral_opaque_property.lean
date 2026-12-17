import Proofs.scheme_derivation_covering

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace
open scoped TensorProduct

theorem integral_implies_opaque_property_two : splitting_field_implication := by
  intro extended_scheme_structure_instance hI E A _ _ _ _ _ _ C _ _ 𝒳 f i hM U hU
  obtain ⟨_, e, hg, he, hr, -, -⟩ := hI E A C 𝒳 f i hM
  have := hM.proper
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hU x⟩)
  refine ⟨s.card, fun k => (s.equivFin.symm k).1, fun W hW => ?_⟩
  obtain ⟨x, hx⟩ := (extended_scheme_structure_instance.centre A 𝒳 f (W.comap e.toRingHom) fun a => by
    rw [ValuationSubring.mem_comap]
    change e (section_ring_hom f a) ∈ W
    rw [he]
    exact hW a).exists
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  refine ⟨s.equivFin ⟨z, hz⟩, fun h a => ?_⟩
  have hxU : x ∈ U (s.equivFin.symm (s.equivFin ⟨z, hz⟩)).1 := by simpa using hxz
  have g : genericPoint 𝒳 ∈ U (s.equivFin.symm (s.equivFin ⟨z, hz⟩)).1 := hg ▸ h
  rw [← hr _ g h a]
  exact hx.1 (((extended_scheme_structure_instance.sections A 𝒳 f _ g).2.1 _).1 ⟨g, a, rfl⟩ x hxU)

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
