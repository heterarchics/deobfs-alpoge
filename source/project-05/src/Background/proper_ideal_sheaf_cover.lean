import Mathlib
import Background.blowup_scheme_morphism
import Background.rees_algebra_adjoin
import Background.scheme_ideal_sheaf
import Background.ideal_sheaf_spec
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_of_ideal_top_of_ideal {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem ideal_map_iso_inv_hom {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem exists_proper_cover_noetherian (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      normalized_blowup π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Ideal A, ideal_sheaf_smooth_resolution.ideal_sheaf_data_of_ideal J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [ideal_sheaf_smooth_resolution.ideal_sheaf_data_of_ideal_unfold, ideal_map_iso_inv_hom (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact ideal_sheaf_of_ideal_top_of_ideal I
  refine ⟨ideal_sheaf_smooth_resolution.proj_scheme_of_ideal J, ideal_sheaf_smooth_resolution.blowup_to_spec_2.blowup_to_spec J, ?_,
    ideal_sheaf_smooth_resolution.rees_algebra_is_proper J⟩
  rw [← left_kernel_of_one_minus_eps]
  exact ideal_sheaf_smooth_resolution.closed_immersion_is_closed_embedding J

theorem exists_proper_cover (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), normalized_blowup π I ∧ AlgebraicGeometry.IsProper π :=
  exists_proper_cover_noetherian (↑R) I

theorem proper_of_ideal_cover_affine {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : normalized_blowup p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, h_proper⟩ :=
    exists_proper_cover Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : normalized_blowup (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.lifting_property_iso_invariance Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.ring_hom_factorization_derivation_valuation_restriction_tools_dup (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.ring_hom_factorization_derivation_valuation_restriction_tools_dup π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.lift_injective_chain_submodule_lifts hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.lift_injective_chain_submodule_lifts hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := h_proper
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem proper_morphism_restrict_open {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (h : AlgebraicGeometry.IsProper (pullback.snd f U.ι)) :
    AlgebraicGeometry.IsProper (AlgebraicGeometry.morphismRestrict f U) := by
  have key : (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
      AlgebraicGeometry.morphismRestrict f U = pullback.snd f U.ι := by
    simp [AlgebraicGeometry.morphismRestrict]
  have h2 : AlgebraicGeometry.IsProper
      ((AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
        AlgebraicGeometry.morphismRestrict f U) := by
    rw [key]; exact h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.IsProper)
    (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom
    (AlgebraicGeometry.morphismRestrict f U)).mp h2

private theorem affine_open_noetherian_ring {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem normalized_blowup_is_proper : proper_morphism_condition.{u} := by
  intro X X' hX π Z morphism_evaluation_at_points
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := affine_open_noetherian_ring U
  exact proper_morphism_restrict_open π (U : X.Opens)
    (proper_of_ideal_cover_affine (Z.comap (U : X.Opens).ι)
      (morphism_evaluation_at_points.lifting_property_open_immersion_stable (U : X.Opens).ι))

theorem formal_completion_proper {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) : AlgebraicGeometry.IsProper π :=
  normalized_blowup_is_proper X X' π I h

theorem formal_completion_locally_of_finite_type {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := formal_completion_proper h
  infer_instance

theorem formal_completion_quasi_compact {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) : AlgebraicGeometry.QuasiCompact π := by
  have := formal_completion_proper h
  infer_instance

end ideal_sheaf_smooth_resolution
