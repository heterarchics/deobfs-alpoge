import Mathlib
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.inductive_tower_preservation
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem identity_is_smooth :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem identity_is_surjective :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem comap_of_composition :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem smooth_stable_under_base_change :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem comap_proper_ideal_surjective :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z morphism_evaluation_at_points
  have kernel_nonzero : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact morphism_evaluation_at_points ((Scheme.IdealSheafData.eq_top_iff_support_empty Z).mpr he)
  obtain ⟨x, hx⟩ := kernel_nonzero
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem fiber_over_field_is_flat :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (pullback_fst_specialization_map T K f) := by
  intro T K _ f
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base K f) := spec_map_field_hom_flat ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.stratum_inclusion (spec_map_of_field_hom T.base K f)).flip)
    homogeneous_lift_valuation_coefficient_matrix_encoding

theorem fiber_over_field_is_surjective :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (pullback_fst_specialization_map T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (spec_map_of_field_hom T.base K f) :=
    spec_map_field_hom_surjective ..
  exact surjective_of_pullback T.stratum_inclusion
    (CategoryTheory.Limits.pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base K f))
    (spec_map_of_field_hom T.base K f) (pullback_fst_specialization_map T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.stratum_inclusion (spec_map_of_field_hom T.base K f)).flip

theorem fiber_over_field_preserves_proper_ideal :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (pullback_fst_specialization_map T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (pullback_fst_specialization_map T K f) :=
    fiber_over_field_is_surjective T K f
  exact comap_proper_ideal_surjective _ _ (pullback_fst_specialization_map T K f) I hI

end ideal_sheaf_smooth_resolution
