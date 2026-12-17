import Mathlib
import Background.scheme_open_cover_reduced
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem base_change_pullback_commutes (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (base_change_projection_to_X (c ≫ f) K ≫ c) ≫ f = base_change_projection_to_SpecK (c ≫ f) K ≫ spec_field_extension k K := by
  rw [Category.assoc]
  exact pullback.condition

def base_change_morphism_ideal_sheaf_smooth_resolution (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    base_change_along_field_ext (c ≫ f) K ⟶ base_change_along_field_ext f K :=
  pullback.lift (base_change_projection_to_X (c ≫ f) K ≫ c) (base_change_projection_to_SpecK (c ≫ f) K)
    (base_change_pullback_commutes f c K)

@[simp]
theorem base_change_morphism_first_projection (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    base_change_morphism_ideal_sheaf_smooth_resolution f c K ≫ base_change_projection_to_X f K = base_change_projection_to_X (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem base_change_morphism_second_projection (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    base_change_morphism_ideal_sheaf_smooth_resolution f c K ≫ base_change_projection_to_SpecK f K = base_change_projection_to_SpecK (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem morphism_property_of_pullback_right {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem base_change_is_pullback (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (base_change_morphism_ideal_sheaf_smooth_resolution f c K) (base_change_projection_to_X (c ≫ f) K) (base_change_projection_to_X f K) c := by
  have h1 : IsPullback (base_change_projection_to_SpecK (c ≫ f) K) (base_change_projection_to_X (c ≫ f) K)
      (spec_field_extension k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (spec_field_extension k K)).flip
  have h2 : IsPullback (base_change_projection_to_SpecK f K) (base_change_projection_to_X f K) (spec_field_extension k K) f :=
    (IsPullback.of_hasPullback f (spec_field_extension k K)).flip
  refine IsPullback.of_right ?_ (base_change_morphism_first_projection f c K) h2
  rw [base_change_morphism_second_projection]
  exact h1

theorem base_change_preserves_etale (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (base_change_morphism_ideal_sheaf_smooth_resolution f c K) :=
  morphism_property_of_pullback_right (P := @Etale) (base_change_is_pullback f c K) ‹Etale c›

instance base_change_etale_instance (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (base_change_morphism_ideal_sheaf_smooth_resolution f c K) :=
  base_change_preserves_etale f c K

theorem base_change_preserves_surjective (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (base_change_morphism_ideal_sheaf_smooth_resolution f c K) :=
  morphism_property_of_pullback_right (P := @Surjective) (base_change_is_pullback f c K) ‹Surjective c›

instance base_change_surjective_instance (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (base_change_morphism_ideal_sheaf_smooth_resolution f c K) :=
  base_change_preserves_surjective f c K

theorem base_change_preserves_affine (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (base_change_along_field_ext p K) := by
  have : IsAffineHom (base_change_projection_to_X p K) :=
    morphism_property_of_pullback_right (P := @IsAffineHom) (IsPullback.of_hasPullback p (spec_field_extension k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := base_change_projection_to_X p K)

theorem base_change_composite_is_affine (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (base_change_along_field_ext (c ≫ f) K) :=
  base_change_preserves_affine (c ≫ f) K

private theorem isReduced_of_stalks_reduced_ideal_sheaf_smooth_resolution_3 (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem open_immersion_reduced_stalks {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem isReduced_of_open_cover {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (morphism_evaluation_at_points : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine isReduced_of_stalks_reduced_ideal_sheaf_smooth_resolution_3 Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := morphism_evaluation_at_points i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem coproduct_point_covered_ideal_sheaf_smooth_resolution_3 {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem pullback_surj_onto_second {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem reduced_base_change_open_cover (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (base_change_along_field_ext f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (base_change_along_field_ext (disjoint_union_to_scheme_morphism X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K) ≫
        base_change_morphism_ideal_sheaf_smooth_resolution f (disjoint_union_to_scheme_morphism X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K))
      (base_change_projection_to_X f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K)).flip
      (base_change_is_pullback f (disjoint_union_to_scheme_morphism X U) K)
    rwa [sigma_composes_with_union_morphism X U i] at h
  refine isReduced_of_open_cover
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K) ≫
        base_change_morphism_ideal_sheaf_smooth_resolution f (disjoint_union_to_scheme_morphism X U) K) :=
      morphism_property_of_pullback_right (P := @IsOpenImmersion) (hsq i) inferInstance
    exact open_immersion_reduced_stalks
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K) ≫
        base_change_morphism_ideal_sheaf_smooth_resolution f (disjoint_union_to_scheme_morphism X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := coproduct_point_covered_ideal_sheaf_smooth_resolution_3 (fun i => (U i).toScheme)
      ((base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := pullback_surj_onto_second (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection_to_X (disjoint_union_to_scheme_morphism X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem existence_smooth_cover_reduced (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (base_change_along_field_ext f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : base_change_along_field_ext (c ≫ f) K ⟶ base_change_along_field_ext f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (base_change_along_field_ext (c ≫ f) K) ∧ IsReduced (base_change_along_field_ext (c ≫ f) K) ∧
        LocallyOfFiniteType (base_change_projection_to_SpecK (c ≫ f) K) ∧
        QuasiCompact (base_change_projection_to_SpecK (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ base_change_projection_to_SpecK f K = base_change_projection_to_SpecK (c ≫ f) K ∧
        g ≫ base_change_projection_to_X f K = base_change_projection_to_X (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, h_affine_open_5, h_cover_5⟩ := finite_affine_open_cover_of_compact X
  have := hι
  have affine_open_image : IsAffine (disjoint_union_of_opens X U) := isAffine_of_affine_open_cover X U h_affine_open_5
  have hsurj : Surjective (disjoint_union_to_scheme_morphism X U) := cover_morphism_surjective X U h_cover_5
  have hqc : QuasiCompact (disjoint_union_to_scheme_morphism X U ≫ f) := inferInstance
  have affine_endomorphism : IsAffine (base_change_along_field_ext (disjoint_union_to_scheme_morphism X U ≫ f) K) :=
    base_change_composite_is_affine f (disjoint_union_to_scheme_morphism X U) K
  refine ⟨disjoint_union_of_opens X U, disjoint_union_to_scheme_morphism X U, base_change_morphism_ideal_sheaf_smooth_resolution f (disjoint_union_to_scheme_morphism X U) K,
    affine_open_image, inferInstance, inferInstance, hqc, inferInstance, hsurj, affine_endomorphism,
    reduced_base_change_open_cover f K U, ?_, ?_, inferInstance, inferInstance,
    base_change_morphism_second_projection f (disjoint_union_to_scheme_morphism X U) K,
    base_change_morphism_first_projection f (disjoint_union_to_scheme_morphism X U) K⟩
  · exact morphism_property_of_pullback_right (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (disjoint_union_to_scheme_morphism X U ≫ f) (spec_field_extension k K)).flip inferInstance
  · exact morphism_property_of_pullback_right (P := @QuasiCompact)
      (IsPullback.of_hasPullback (disjoint_union_to_scheme_morphism X U ≫ f) (spec_field_extension k K)).flip inferInstance

end

end ideal_sheaf_smooth_resolution
