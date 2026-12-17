import Mathlib
import Background.cosimplicial_transitions
import Background.good_resolution_criterion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section section_name_46

variable {X : Scheme.{u}}

theorem blowup_sequence.diagram_morphism_refl_id (s : blowup_sequence X) (i : ℕ) :
    s.val_tendsto_inf (le_refl i) = 𝟙 (s.blowup_sequence_term i) := by
  rw [s.cosimplicial_object_transition_compat]
  simp

def blowup_sequence.filtration_eq_iso (s : blowup_sequence X) {i j : ℕ} (h : i = j) : s.blowup_sequence_term i ≅ s.blowup_sequence_term j :=
  eqToIso (congrArg s.blowup_sequence_term h)

theorem blowup_sequence.filtration_eq_iso_compat (s : blowup_sequence X) {i j : ℕ} (h : i = j) :
    (s.filtration_eq_iso h).hom ≫ s.stratum_inclusion j = s.stratum_inclusion i := by
  subst h
  simp [blowup_sequence.filtration_eq_iso]

end section_name_46

structure filtration_morphism_data {S T : Scheme.{u}} (φ : T ⟶ S) (s' : blowup_sequence T)
    (s : blowup_sequence S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.blowup_sequence_term i ≅ (pullback φ (s.stratum_inclusion (reindex i)) : Scheme.{u}))
  local_resolution_length_preserved : reindex s'.length = s.length
  filtration_bound_2 : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.stratum_inclusion (reindex i)) = s'.stratum_inclusion i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.stratum_inclusion (reindex i)))

theorem filtration_morphism_nonempty {S T : Scheme.{u}} (φ : T ⟶ S) (s' : blowup_sequence T)
    (s : blowup_sequence S) (h : stratification_lift φ s' s) : Nonempty (filtration_morphism_data φ s' s) := by
  unfold stratification_lift at h
  obtain ⟨r, e, hlt, hmono, hlen, h_frobenius_prop, hfst, blowup_down, center_eq_comap_3⟩ := h
  have h_forall_lt : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support) := by
    intro i hi
    refine ⟨fun hj => (h_frobenius_prop i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (h_frobenius_prop i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, h_forall_lt, hfst, center_eq_comap_3⟩⟩

structure WittVectorDataStructure (k : Type u) [h_field_inst : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : blowup_sequence X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, blowup_sequence (cover.X i)
  isPullback : ∀ i : cover.I₀, stratification_lift (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  top_is_zero_or_one : ∀ i : cover.I₀,
    @is_good_resolution k h_field_inst (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] WittVectorDataStructure.finiteType

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

def local_resolution_filtration_morphism (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    filtration_morphism_data (d.cover.f i) (d.seq i) s :=
  (filtration_morphism_nonempty (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def tsum_sigma_equiv_reindex (d : WittVectorDataStructure k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.local_resolution_filtration_morphism i).reindex

def local_resolution_iso (d : WittVectorDataStructure k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).blowup_sequence_term j ≅ (pullback (d.cover.f i) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i j)) : Scheme.{u})) :=
  (d.local_resolution_filtration_morphism i).iso j hj

theorem local_resolution_length_preserved (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    d.tsum_sigma_equiv_reindex i (d.seq i).length = s.length :=
  (d.local_resolution_filtration_morphism i).local_resolution_length_preserved

theorem local_resolution_iso_fst_compat (d : WittVectorDataStructure k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.local_resolution_iso i j hj).hom ≫ pullback.fst (d.cover.f i) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i j))
      = (d.seq i).stratum_inclusion j :=
  (d.local_resolution_filtration_morphism i).iso_hom_fst j hj

theorem center_comap_pullback_snd_eq (d : WittVectorDataStructure k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.tsum_sigma_equiv_reindex i j)).comap
        ((d.local_resolution_iso i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i j))) :=
  (d.local_resolution_filtration_morphism i).center_eq j hj

theorem center_index_support_iff (d : WittVectorDataStructure k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.tsum_sigma_equiv_reindex i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.stratum_inclusion j))).support) :=
  (d.local_resolution_filtration_morphism i).filtration_bound_2 j hj

theorem pullback_at_length_eq (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.top_stratum_inclusion : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.stratum_inclusion (d.tsum_sigma_equiv_reindex i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.stratum_inclusion s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.stratum_inclusion n) : Scheme.{u}))
      (d.local_resolution_length_preserved i)
  have h2 : (pullback (d.cover.f i) (s.stratum_inclusion s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.top_stratum_inclusion : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.cosimplicial_object_last_map_eq_top.symm
  exact h1.trans h2

def seq_top_iso_pullback (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.top_stratum_inclusion : Scheme.{u})) :=
  (d.local_resolution_iso i (d.seq i).length le_rfl).trans (eqToIso (d.pullback_at_length_eq i))

private theorem eq_to_hom_pullback_fst_compat {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem scheme_comp_base_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem iso_hom_comp_pullback_fst_eq_seq_top (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    (d.seq_top_iso_pullback i).hom ≫ pullback.fst (d.cover.f i) s.top_stratum_inclusion = (d.seq i).top_stratum_inclusion := by
  have hg : eqToHom (congrArg s.blowup_sequence_term (d.local_resolution_length_preserved i)) ≫ s.top_stratum_inclusion
      = s.stratum_inclusion (d.tsum_sigma_equiv_reindex i (d.seq i).length) := by
    rw [s.cosimplicial_object_last_map_eq_top]
    exact s.filtration_eq_iso_compat (d.local_resolution_length_preserved i)
  have key := eq_to_hom_pullback_fst_compat (d.cover.f i)
    (congrArg s.blowup_sequence_term (d.local_resolution_length_preserved i)) hg (d.pullback_at_length_eq i)
  have e1 : (d.seq_top_iso_pullback i).hom
      = (d.local_resolution_iso i (d.seq i).length le_rfl).hom ≫ eqToHom (d.pullback_at_length_eq i) := rfl
  rw [e1, Category.assoc, key, d.local_resolution_iso_fst_compat i (d.seq i).length le_rfl,
    (d.seq i).cosimplicial_object_last_map_eq_top]

def cover_map_smooth_locus_cover_resolution (d : WittVectorDataStructure k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.seq_top_iso_pullback i).hom ≫ pullback.snd (d.cover.f i) s.top_stratum_inclusion

theorem cover_map_def (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    d.cover_map_smooth_locus_cover_resolution i = (d.seq_top_iso_pullback i).hom ≫ pullback.snd (d.cover.f i) s.top_stratum_inclusion :=
  rfl

theorem cover_map_is_open_immersion (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.cover_map_smooth_locus_cover_resolution i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.cover_map_def i]
  infer_instance

instance cover_map_open_immersion_instance (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.cover_map_smooth_locus_cover_resolution i) :=
  d.cover_map_is_open_immersion i

theorem cover_map_commutes (d : WittVectorDataStructure k f s) (i : d.cover.I₀) :
    d.cover_map_smooth_locus_cover_resolution i ≫ s.top_stratum_inclusion = (d.seq i).top_stratum_inclusion ≫ d.cover.f i := by
  rw [d.cover_map_def i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.iso_hom_comp_pullback_fst_eq_seq_top i]

theorem cover_map_surjective_on_points (d : WittVectorDataStructure k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.cover_map_smooth_locus_cover_resolution i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.top_stratum_inclusion.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.top_stratum_inclusion.base x), (d.seq_top_iso_pullback _).inv.base p, ?_⟩
  have h2 : (d.seq_top_iso_pullback (d.cover.idx (s.top_stratum_inclusion.base x))).inv ≫
      d.cover_map_smooth_locus_cover_resolution (d.cover.idx (s.top_stratum_inclusion.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.top_stratum_inclusion.base x))) s.top_stratum_inclusion := by
    rw [d.cover_map_def, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.top_stratum_inclusion.base x))) s.top_stratum_inclusion : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [scheme_comp_base_apply] at h3
  exact h3.trans hp2

private theorem cover_jointly_surjective (d : WittVectorDataStructure k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.cover_map_smooth_locus_cover_resolution i) y = x :=
  fun x => d.cover_map_surjective_on_points x

def open_cover_construction (d : WittVectorDataStructure k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.cover_map_smooth_locus_cover_resolution i) d.cover_jointly_surjective
    (fun i => d.cover_map_is_open_immersion i)

theorem smooth_locus_pullback_commutes (d : WittVectorDataStructure k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem closed_support_preimage_eq (d : WittVectorDataStructure k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((singular_locus_closed f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((singular_locus_closed (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.smooth_locus_pullback_commutes i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution

end
