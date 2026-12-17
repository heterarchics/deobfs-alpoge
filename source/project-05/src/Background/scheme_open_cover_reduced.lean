import Mathlib
import Background.noetherian_affine_morphisms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

universe u

noncomputable abbrev disjoint_union_of_opens (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) : Scheme.{u} :=
  ∐ fun i => (U i).toScheme

noncomputable abbrev disjoint_union_to_scheme_morphism (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    disjoint_union_of_opens Y U ⟶ Y :=
  Sigma.desc fun i => (U i).ι

theorem sigma_composes_with_union_morphism (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ disjoint_union_to_scheme_morphism Y U = (U i).ι := by
  simp

theorem sigma_comp_cover_morphism_eq_comp (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) (i : ι)
    {Z : Scheme.{u}} (h : Y ⟶ Z) :
    Sigma.ι (fun i => (U i).toScheme) i ≫ disjoint_union_to_scheme_morphism Y U ≫ h = (U i).ι ≫ h := by
  simp

theorem isAffine_of_affine_open_cover (Y : Scheme.{u}) {ι : Type u} [Finite ι] (U : ι → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) : IsAffine (disjoint_union_of_opens Y U) := by
  have : ∀ i, IsAffine (U i).toScheme := fun i => hU i
  exact inferInstanceAs (IsAffine (∐ fun i => (U i).toScheme))

private theorem isReduced_of_ring_equiv_ideal_sheaf
    {A B : Type u} [CommRing A] [CommRing B] [_root_.IsReduced B] (e : A ≃+* B) :
    _root_.IsReduced A :=
  ⟨fun _ hx => e.injective (((hx.map e).eq_zero).trans (map_zero e).symm)⟩

private theorem isReduced_of_stalks_reduced_ideal_sheaf_smooth_resolution_2 (X : Scheme.{u})
    (h : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)) : IsReduced X := by
  have := h
  exact isReduced_of_isReduced_stalk X

theorem isReduced_coproduct_of_reduced (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (disjoint_union_of_opens Y U) := by
  refine isReduced_of_stalks_reduced_ideal_sheaf_smooth_resolution_2 _ ?_
  intro x
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun i => (U i).toScheme).surjective x
  have hx' : (Sigma.ι (fun i => (U i).toScheme) i).base y = x := by simpa using hx
  subst hx'
  exact isReduced_of_ring_equiv_ideal_sheaf
    (((asIso ((Sigma.ι (fun i => (U i).toScheme) i).stalkMap y)).commRingCatIsoToRingEquiv).trans
      ((asIso (((U i).ι).stalkMap y)).commRingCatIsoToRingEquiv.symm))

instance isReduced_coproduct_instance (Y : Scheme.{u}) [IsReduced Y] {ι : Type u} (U : ι → Y.Opens) :
    IsReduced (disjoint_union_of_opens Y U) :=
  isReduced_coproduct_of_reduced Y U

theorem etale_is_zariski_local_at_source : IsZariskiLocalAtSource (@Etale.{u}) := by
  have r_exists : HasRingHomProperty (@Etale.{u}) RingHom.Etale := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Etale.{u}) _ r_exists

theorem etale_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Etale (f i)) : Etale (Sigma.desc f) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := etale_is_zariski_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc hf

theorem etale_cover_morphism (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (disjoint_union_to_scheme_morphism Y U) := by
  have hloc : IsZariskiLocalAtSource (@Etale.{u}) := etale_is_zariski_local_at_source
  exact IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance

instance etale_cover_morphism_instance (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    Etale (disjoint_union_to_scheme_morphism Y U) :=
  etale_cover_morphism Y U

theorem locally_of_finite_type_cover_morphism (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (disjoint_union_to_scheme_morphism Y U) := by
  have : Etale (disjoint_union_to_scheme_morphism Y U) := etale_cover_morphism Y U
  infer_instance

instance locally_of_finite_type_cover_instance (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens) :
    LocallyOfFiniteType (disjoint_union_to_scheme_morphism Y U) :=
  locally_of_finite_type_cover_morphism Y U

theorem cover_morphism_surjective (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (hU : iSup U = ⊤) : Surjective (disjoint_union_to_scheme_morphism Y U) := by
  constructor
  intro y
  have hy : y ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  refine ⟨(Sigma.ι (fun i => (U i).toScheme) i).base (⟨y, hi⟩ : ↥((U i).toScheme)), ?_⟩
  exact congrArg (fun f : (U i).toScheme ⟶ Y => f.base (⟨y, hi⟩ : ↥((U i).toScheme)))
    (sigma_composes_with_union_morphism Y U i)

private theorem exists_affine_open_containing_point_basic (Y : Scheme.{u}) (x : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := by
  refine ⟨(Y.affineOpenCover.3 (Y.affineOpenCover.4 x)).opensRange,
    isAffineOpen_opensRange _, ?_⟩
  exact Y.affineOpenCover.5 x

theorem finite_affine_open_cover_of_compact (Y : Scheme.{u}) [CompactSpace Y] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ := by
  classical
  choose V hV hxV using exists_affine_open_containing_point_basic Y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Y => (V x : Set Y))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨{ x : Y // x ∈ t }, inferInstance, fun i => V i.1, fun i => hV i.1, ?_⟩
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

private theorem spec_field_subsingleton (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem exists_etale_affine_smooth_cover {k : Type u} [Field k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsReduced Y] :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (g : W ⟶ Y),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType q ∧ QuasiCompact q ∧
        Etale g ∧ Surjective g ∧ g ≫ p = q := by
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := spec_field_subsingleton k
  have hcs : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have linear_bound_2 : CompactSpace ↥Y := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  obtain ⟨ι, hι, U, h_affine_open_5, term_rrixas⟩ := finite_affine_open_cover_of_compact Y
  have : Finite ι := hι
  have hW : IsAffine (disjoint_union_of_opens Y U) := isAffine_of_affine_open_cover Y U h_affine_open_5
  have : CompactSpace ↥(disjoint_union_of_opens Y U) := inferInstance
  refine ⟨disjoint_union_of_opens Y U, disjoint_union_to_scheme_morphism Y U ≫ p, disjoint_union_to_scheme_morphism Y U, hW,
    isReduced_coproduct_of_reduced Y U, ?_, ?_, etale_cover_morphism Y U,
    cover_morphism_surjective Y U term_rrixas, rfl⟩
  · infer_instance
  · exact quasi_compact_of_subsingleton_target _

theorem smooth_is_zariski_local_at_source_ideal_sheaf_smooth_resolution_3 : IsZariskiLocalAtSource (@Smooth.{u}) := by
  have r_exists : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) _ r_exists

instance smooth_is_zariski_local_at_source_instance : IsZariskiLocalAtSource (@Smooth.{u}) :=
  smooth_is_zariski_local_at_source_ideal_sheaf_smooth_resolution_3

theorem smooth_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Smooth (f i)) : Smooth (Sigma.desc f) :=
  IsZariskiLocalAtSource.sigmaDesc hf

end ideal_sheaf_smooth_resolution
