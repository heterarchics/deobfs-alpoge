import Mathlib
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.boundary_pair_structure
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def ideal_sheaf_comap_base_compatible (T : torsion_data.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
    (torsion_data.mk T.base B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
    b ≫ T.stratum_inclusion = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      ideal_sheaf_order (A.comap q) y = ideal_sheaf_order A (q.base y)

theorem smooth_morphism_satisfies_comap_compat (T : torsion_data.{u}) (_hT : T.good_hypotheses)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    ideal_sheaf_comap_base_compatible T g := by
  intro B b pB bounded_rational_matrix_lie_algebra_height_and_submodule EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact smooth_comap_ideal_sheaf_stalk_eq T.base pB q A y

theorem generic_fiber_satisfies_comap_compat (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (_hT : T.good_hypotheses) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    ideal_sheaf_comap_base_compatible T (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  intro B b pB bounded_rational_matrix_lie_algebra_height_and_submodule EB hB hcomm Q q p hpb A y
  have h_det_norm_lower_bound : IsPullback q (p ≫ pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f)) pB
      (spec_map_of_field_hom T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  have he : h_det_norm_lower_bound.isoPullback.hom ≫ pullback.fst pB (spec_map_of_field_hom T.base L f) = q :=
    h_det_norm_lower_bound.isoPullback_hom_fst
  have : IsOpenImmersion h_det_norm_lower_bound.isoPullback.hom := inferInstance
  have v_le_bound_expr := hG.torsion_good_implies (torsion_data.mk T.base B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB) hB L f A
      (h_det_norm_lower_bound.isoPullback.hom.base y)
  have hq : (pullback.fst pB (spec_map_of_field_hom T.base L f)).base (h_det_norm_lower_bound.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc ideal_sheaf_order (A.comap q) y
      = ideal_sheaf_order (A.comap (h_det_norm_lower_bound.isoPullback.hom ≫
          pullback.fst pB (spec_map_of_field_hom T.base L f))) y := by
        rw [he]
    _ = ideal_sheaf_order ((A.comap (pullback.fst pB (spec_map_of_field_hom T.base L f))).comap
          h_det_norm_lower_bound.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = ideal_sheaf_order (A.comap (pullback.fst pB (spec_map_of_field_hom T.base L f)))
          (h_det_norm_lower_bound.isoPullback.hom.base y) :=
        ideal_sheaf_comap_open_immersion _ _ y
    _ = ideal_sheaf_order A ((pullback.fst pB (spec_map_of_field_hom T.base L f)).base
          (h_det_norm_lower_bound.isoPullback.hom.base y)) := v_le_bound_expr
    _ = ideal_sheaf_order A (q.base y) := by rw [hq]

end ideal_sheaf_smooth_resolution

end
