import Mathlib
import Background.scheme_open_cover_reduced

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

universe u

private theorem is_reduced_of_open_cover {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem coproduct_point_covered_ideal_sheaf_smooth_resolution_2 {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem quasi_compact_of_compact_space {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have inv_decomp_hypotheses : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [inv_decomp_hypotheses]
    simpa using isCompact_univ

private theorem quasi_compact_affine_locally_finite_type {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun bounded_degree_growth_condition_def hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' bounded_degree_growth_condition_def)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem pullback_reduced_of_reduced (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (disjoint_union_to_scheme_morphism Y U)) := by
  refine is_reduced_of_open_cover
    (fun i => pullback.fst (pullback.snd g' (disjoint_union_to_scheme_morphism Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have open_immersion_iso : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ disjoint_union_to_scheme_morphism Y U) := by
      rw [sigma_composes_with_union_morphism]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ disjoint_union_to_scheme_morphism Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ disjoint_union_to_scheme_morphism Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (disjoint_union_to_scheme_morphism Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      coproduct_point_covered_ideal_sheaf_smooth_resolution_2 (fun j => (U j).toScheme)
        ((pullback.snd g' (disjoint_union_to_scheme_morphism Y U)).base x)
    obtain ⟨z, coordinate_satisfies_H, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (disjoint_union_to_scheme_morphism Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, coordinate_satisfies_H⟩

theorem pullback_compact_of_quasi_compact (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (disjoint_union_to_scheme_morphism Y U)) := by
  have : IsAffine (disjoint_union_of_opens Y U) := isAffine_of_affine_open_cover Y U hU
  have : CompactSpace ↥(disjoint_union_of_opens Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (disjoint_union_to_scheme_morphism Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem etale_covering_exists {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (disjoint_union_to_scheme_morphism Y U) ≫ q = s := by
  have : QuasiCompact g' := quasi_compact_affine_locally_finite_type q g'
  have : IsReduced (pullback g' (disjoint_union_to_scheme_morphism Y U)) :=
    pullback_reduced_of_reduced Y U W' g'
  have : CompactSpace ↥(pullback g' (disjoint_union_to_scheme_morphism Y U)) :=
    pullback_compact_of_quasi_compact Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (disjoint_union_to_scheme_morphism Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (disjoint_union_to_scheme_morphism Y U) ≫ q) :=
    quasi_compact_of_compact_space _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ :=
    exists_etale_affine_smooth_cover (pullback g' (disjoint_union_to_scheme_morphism Y U))
      (pullback.fst g' (disjoint_union_to_scheme_morphism Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩

theorem etale_composed_with_pullback_fst (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (disjoint_union_to_scheme_morphism Y U)) := by
  have : Etale (pullback.fst g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  infer_instance

theorem etale_composed_with_pullback_snd (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (disjoint_union_to_scheme_morphism Y U)) := by
  have : Etale (pullback.snd g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  infer_instance

theorem surjective_composed_with_pullback_fst (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (disjoint_union_to_scheme_morphism Y U)) := by
  have := cover_morphism_surjective Y U hU
  have : Surjective (pullback.fst g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  infer_instance

theorem surjective_snd_of_surjective_pullback_to_cover (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (disjoint_union_to_scheme_morphism Y U)) := by
  have : Surjective (pullback.snd g' (disjoint_union_to_scheme_morphism Y U)) := inferInstance
  infer_instance

theorem pullback_fst_snd_commute (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (disjoint_union_to_scheme_morphism Y U)) :
    r ≫ pullback.fst g' (disjoint_union_to_scheme_morphism Y U) ≫ g' =
      r ≫ pullback.snd g' (disjoint_union_to_scheme_morphism Y U) ≫ disjoint_union_to_scheme_morphism Y U := by
  rw [pullback.condition]

end ideal_sheaf_smooth_resolution
