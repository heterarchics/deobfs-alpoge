import Mathlib
import Background.filtration_morphism_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

theorem cover_is_pullback (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    IsPullback (d.cover_map_smooth_locus_cover_resolution i) ((d.seq i).top_stratum_inclusion) s.top_stratum_inclusion (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).top_stratum_inclusion) (d.cover_map_smooth_locus_cover_resolution i) (d.cover.f i) s.top_stratum_inclusion :=
    ⟨(d.cover_map_commutes i).symm⟩
  have h : IsPullback ((d.seq i).top_stratum_inclusion) (d.cover_map_smooth_locus_cover_resolution i) (d.cover.f i) s.top_stratum_inclusion :=
    IsPullback.of_iso_pullback hsq (d.seq_top_iso_pullback i) (d.iso_hom_comp_pullback_fst_eq_seq_top i)
      (d.cover_map_def i).symm
  exact h.flip

private theorem cover_snd_is_iso (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.top_stratum_inclusion ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.top_stratum_inclusion f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).top_stratum_inclusion) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have h_det_norm_lower_bound := ht.paste_vert (d.cover_is_pullback i).flip
  have hw : (((d.seq i).top_stratum_inclusion ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).top_stratum_inclusion ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.cover_map_smooth_locus_cover_resolution i)
        ≫ s.top_stratum_inclusion := by
    rw [Category.assoc, hc.w]
    exact h_det_norm_lower_bound.w
  have hsq : IsPullback ((d.seq i).top_stratum_inclusion ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.top_stratum_inclusion ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact h_det_norm_lower_bound
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).top_stratum_inclusion ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.smooth_locus_pullback_commutes i]
    exact (d.top_is_zero_or_one i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.top_stratum_inclusion ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.top_stratum_inclusion ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem cover_surjective_on_smooth_locus (d : WittVectorDataStructure k f s) :
    ∀ x : ↥(f.smoothLocus.toScheme), ∃ (i : d.cover.I₀)
      (y : ↥((d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)),
        (d.cover.f i ∣_ f.smoothLocus) y = x := by
  intro x
  have hsup : (⨆ i, (d.cover.f i).opensRange) = ⊤ := d.cover.iSup_opensRange
  have hx : (x.1 : ↥X) ∈ (⨆ i, (d.cover.f i).opensRange : X.Opens) := by
    rw [hsup]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : (x.1 : ↥X) ∈ Set.range (d.cover.f i).base := hi
  obtain ⟨y₀, hy₀⟩ := hi'
  have hmem : y₀ ∈ (d.cover.f i ⁻¹ᵁ f.smoothLocus) := by
    show (d.cover.f i).base y₀ ∈ f.smoothLocus
    rw [hy₀]
    exact x.2
  refine ⟨i, ⟨y₀, hmem⟩, ?_⟩
  have h2 := congrFun (morphismRestrict_base (d.cover.f i) f.smoothLocus) ⟨y₀, hmem⟩
  refine h2.trans (Subtype.ext ?_)
  exact hy₀

private def smooth_locus_open_cover (d : WittVectorDataStructure k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (cover_surjective_on_smooth_locus d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem smooth_locus_inclusion_is_iso (d : WittVectorDataStructure k f s) :
    IsIso (s.top_stratum_inclusion ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (smooth_locus_open_cover d) (s.top_stratum_inclusion ∣_ f.smoothLocus) i) := by
    intro i
    exact cover_snd_is_iso d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.top_stratum_inclusion ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (smooth_locus_open_cover d) hh
  exact key

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution

end
