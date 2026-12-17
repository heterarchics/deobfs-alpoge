import Mathlib
import Background.flat_morphism_ideal_sheaf
import Background.ideal_sheaf_localization

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem ideal_map_equals_kernel_of_composed {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) :
    I.map f = (I.subschemeι ≫ f).ker := rfl

private theorem ideal_comap_equals_kernel_of_pullback {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    I.comap f = (pullback.fst f I.subschemeι).ker := rfl

theorem ideal_map_comap_pullback_square {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback g' f' f g)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' := by
  have hqc : QuasiCompact (I.subschemeι ≫ f) := inferInstance
  have S : IsPullback (pullback.snd g' I.subschemeι) (pullback.fst g' I.subschemeι ≫ f')
      (I.subschemeι ≫ f) g := (IsPullback.of_hasPullback g' I.subschemeι).flip.paste_vert H
  have homogeneous_scaling : QuasiCompact (pullback.fst g' I.subschemeι ≫ f') := quasi_compact_pullback_desc S
  have h1 := pullback_ker_comap_eq S
  rw [ideal_map_equals_kernel_of_composed, ← h1, Scheme.Hom.ker_comp, ideal_comap_equals_kernel_of_pullback]

theorem ideal_map_comap_pullback_square_alt {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback f' g' g f)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' :=
  ideal_map_comap_pullback_square H.flip I

theorem ideal_map_comap_via_pullback_projections {W X X' : Scheme.{u}} (f : W ⟶ X) (g : X' ⟶ X)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap (pullback.fst f g)).map (pullback.snd f g) :=
  ideal_map_comap_pullback_square (IsPullback.of_hasPullback f g) I

theorem ideal_map_comap_self_pullback_identity {W X Q : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] {p q : Q ⟶ W} (H : IsPullback p q γ γ)
    (I : W.IdealSheafData) (hI : I.comap p = I.comap q) :
    (I.map γ).comap γ = I := by
  have key := ideal_map_comap_pullback_square H I
  rw [hI] at key
  rw [key]
  obtain ⟨s, hsq⟩ : ∃ s : W ⟶ Q, s ≫ q = 𝟙 W :=
    ⟨H.lift (𝟙 W) (𝟙 W) rfl, H.lift_snd _ _ _⟩
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_map_comap I q)
  have h1 := Scheme.IdealSheafData.comap_map_le (I.comap q) q
  have h2 : (((I.comap q).map q).comap q).comap s ≤ ((I.comap q).comap s) :=
    Scheme.IdealSheafData.comap_mono s h1
  rwa [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h2

theorem ideal_sheaf_map_comap_eq_id {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] (I : W.IdealSheafData)
    (hI : I.comap (pullback.fst γ γ) = I.comap (pullback.snd γ γ)) :
    (I.map γ).comap γ = I :=
  ideal_map_comap_self_pullback_identity γ (IsPullback.of_hasPullback γ γ) I hI

theorem ideal_sheaf_comap_map_eq_id {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.Surjective γ]
    (Z : X.IdealSheafData) (I : W.IdealSheafData) (hI : Z.comap γ = I) :
    Z = I.map γ := by
  subst hI
  refine flat_morphism_ideal_sheaf.flat_surjective_comap_ideal_sheaf_eq_implies_eq γ _ _ ?_
  refine (ideal_sheaf_map_comap_eq_id γ (Z.comap γ) ?_).symm
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, pullback.condition]

end ideal_sheaf_smooth_resolution
