import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf_2
import Background.rees_algebra_graded
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

variable {R : Type u} [CommRing R]

def ideal_sheaf_data_of_ideal (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem ideal_sheaf_data_of_ideal_unfold (I : Ideal R) :
    ideal_sheaf_data_of_ideal I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem ideal_sheaf_data_ideal_on_top (I : Ideal R) :
    (ideal_sheaf_data_of_ideal I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.ofIdealTop_ideal_top_eq_id _

def away_localization_iso_to_section (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) ≅
      Γ(proj_scheme_of_ideal I, blowup_away_open_immersion I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).symm ≪≫
    ((blowup_away_open_immersion I a).appIso ⊤).symm

theorem hom_composition_equals_inv_composition (I : Ideal R) (a : ↥I) :
    (away_localization_iso_to_section I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv ≫
        ((blowup_away_open_immersion I a).appIso ⊤).inv := rfl

theorem hom_element_level_factorization (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    (away_localization_iso_to_section I a).hom.hom x =
      ((blowup_away_open_immersion I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv.hom x) := rfl

private theorem presheaf_map_trivial_open_eq {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem appLE_top_top_eq_appTop {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  presheaf_map_trivial_open_eq (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem appLE_compose_appIso_eq_appTop {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact appLE_top_top_eq_appTop (g ≫ p) _

theorem comm_ring_hom_composition_identity (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (away_localization_ring_hom I a) ≫ (away_localization_iso_to_section I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (blowup_to_spec_2.blowup_to_spec I).appLE ⊤ (blowup_away_open_immersion I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (blowup_to_spec_2.blowup_to_spec I)).symm) := by
  rw [hom_composition_equals_inv_composition, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    appLE_compose_appIso_eq_appTop, spec_map_compatibility_ideal_sheaf_smooth_resolution, algebraMap_eq_away_localization_hom]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem ideal_comap_span_single_element (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (blowup_away_open_immersion I a ''ᵁ ⊤)) :
    ((ideal_sheaf_data_of_ideal I).comap (blowup_to_spec_2.blowup_to_spec I)).ideal ⟨_, hW⟩ =
      Ideal.span {(away_localization_iso_to_section I a).hom.hom (away_localization_ring_hom I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (comm_ring_hom_composition_identity I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((blowup_to_spec_2.blowup_to_spec I).appLE ⊤ (blowup_away_open_immersion I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (blowup_to_spec_2.blowup_to_spec I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(away_localization_iso_to_section I a).hom.hom (away_localization_ring_hom I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, ideal_map_is_span_of_image, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (ideal_sheaf_data_of_ideal I) (blowup_to_spec_2.blowup_to_spec I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (blowup_to_spec_2.blowup_to_spec I)).symm)]
  rw [ideal_sheaf_data_ideal_on_top]
  exact key

theorem holds_for_comap_ideal (I : Ideal R) :
    locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (blowup_to_spec_2.blowup_to_spec I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (blowup_away_open_immersion I a).base :=
    ⟨(affine_open_cover_from_ideal I).idx x, (affine_open_cover_from_ideal I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a))))).image_of_isOpenImmersion
      (blowup_away_open_immersion I a)
  refine ⟨⟨_, hW⟩, (away_localization_iso_to_section I a).hom.hom (away_localization_ring_hom I a (a : R)), ?_, ?_,
    ideal_comap_span_single_element I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact ring_iso_preserves_nonzero_divisors (away_localization_iso_to_section I a) (away_image_is_non_zero_divisor I a)

end ideal_sheaf_smooth_resolution
