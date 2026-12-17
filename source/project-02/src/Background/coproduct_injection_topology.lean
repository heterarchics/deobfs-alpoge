import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Opens

theorem coproduct_open_surjective_range {ι : Type u} (A : ι → Scheme.{u})
    (W : (∐ A).Opens)
    (hW : ∀ j : ι, Set.range (Sigma.ι A j).base ⊆ Set.range W.ι.base) :
    Set.range W.ι.base = Set.univ := by
  have hsplit :
      (Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)) ≫ W.ι = 𝟙 (∐ A) := by
    refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun j => ?_
    simp [IsOpenImmersion.lift_fac]
  refine Set.eq_univ_of_forall fun x => ?_
  refine ⟨(Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)).base x, ?_⟩
  simpa using congrArg (fun f : (∐ A) ⟶ (∐ A) => f.base x) hsplit

end AlgebraicGeometry.Scheme.Opens

namespace ideal_sheaf_smooth_resolution

theorem coprod_inr_range_compl_inl_range (X Y : Scheme.{u}) :
    Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base
      = (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr ..
  exact h.compl_eq.symm

theorem coprod_inl_range_is_closed (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr X Y
  have hopen : IsOpen (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) :=
    (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range
  rw [← isOpen_compl_iff, h.compl_eq]
  exact hopen

private theorem coprod_inl_range_is_open (X Y : Scheme.{u}) :
    IsOpen (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) :=
  (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range

theorem coprod_inr_range_is_closed (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := by
  rw [coprod_inr_range_compl_inl_range X Y, isClosed_compl_iff]
  exact coprod_inl_range_is_open X Y

instance coprod_inl_is_closed_immersion (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    coprod_inl_range_is_closed X Y⟩

instance coprod_inr_is_closed_immersion (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    coprod_inr_range_is_closed X Y⟩

private theorem coprod_inl_base_is_closed_embedding (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
  ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, coprod_inl_range_is_closed X Y⟩

instance coprod_inl_quasi_compact (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (coprod_inl_base_is_closed_embedding X Y).isCompact_preimage hU

private theorem coprod_inr_base_is_closed_embedding (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
  ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, coprod_inr_range_is_closed X Y⟩

instance coprod_inr_quasi_compact (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (coprod_inr_base_is_closed_embedding X Y).isCompact_preimage hU

section Indexed

variable {ι : Type u} (X : ι → Scheme.{u}) [HasCoproduct X]

theorem sigma_injections_have_disjoint_range {i j : ι} (hij : i ≠ j) (x : ↥(X i)) (y : ↥(X j)) :
    (Sigma.ι X i).base x ≠ (Sigma.ι X j).base y := by
  intro h
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff X i j x y).mp h))

private def sigma_coproduct_opens {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y] : (∐ Y).Opens :=
  ⟨⋃ i, Set.range ⇑(Sigma.ι Y i).base,
    isOpen_iUnion fun i => (Sigma.ι Y i).isOpenEmbedding.isOpen_range⟩

private theorem sigma_inl_range_subset_coproduct_opens {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (i : κ) : Set.range ⇑(Sigma.ι Y i).base ⊆ Set.range ⇑(sigma_coproduct_opens Y).ι.base := by
  rw [Scheme.Opens.range_ι]
  intro z hz
  show z ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

private theorem split_epi_base_surjective {A B : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ A)
    (hgh : g ≫ h = 𝟙 A) : Function.Surjective ⇑h.base := by
  intro x
  refine ⟨g.base x, ?_⟩
  have h1 := congrArg (fun m : A ⟶ A => m.base x) hgh
  simpa using h1

private theorem sigma_coproduct_point_covered {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (x : ↥(∐ Y)) : ∃ (i : κ) (y : ↥(Y i)), (Sigma.ι Y i).base y = x := by
  have fiber_product_construction : (Sigma.desc fun i =>
      IsOpenImmersion.lift (sigma_coproduct_opens Y).ι (Sigma.ι Y i) (sigma_inl_range_subset_coproduct_opens Y i)) ≫
        (sigma_coproduct_opens Y).ι = 𝟙 (∐ Y) := by
    apply Sigma.hom_ext
    intro i
    have hfac := IsOpenImmersion.lift_fac (sigma_coproduct_opens Y).ι (Sigma.ι Y i)
      (sigma_inl_range_subset_coproduct_opens Y i)
    simp [hfac]
  obtain ⟨w, hw⟩ := split_epi_base_surjective _ _ fiber_product_construction x
  have hmem : x ∈ Set.range ⇑(sigma_coproduct_opens Y).ι.base := ⟨w, hw⟩
  rw [Scheme.Opens.range_ι] at hmem
  have pair_in_set : x ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base := hmem
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp pair_in_set
  exact ⟨i, y, hy⟩

theorem sigma_inj_range_is_closed (j : ι) : IsClosed (Set.range ⇑(Sigma.ι X j).base) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [Set.mem_compl_iff] at hx
  obtain ⟨i, y, rfl⟩ := sigma_coproduct_point_covered X x
  have hij : i ≠ j := by
    intro h
    subst h
    exact hx ⟨y, rfl⟩
  refine ⟨Set.range ⇑(Sigma.ι X i).base, ?_,
    (Sigma.ι X i).isOpenEmbedding.isOpen_range, Set.mem_range_self y⟩
  intro u hu
  obtain ⟨z, rfl⟩ := hu
  rw [Set.mem_compl_iff]
  intro hmem
  obtain ⟨w, hw⟩ := hmem
  exact sigma_injections_have_disjoint_range X hij z w hw.symm

theorem sigma_inclusion_is_closed_immersion (j : ι) : IsClosedImmersion (Sigma.ι X j) := by
  constructor
  exact ⟨(Sigma.ι X j).isOpenEmbedding.toIsEmbedding, sigma_inj_range_is_closed X j⟩

instance sigma_inclusion_is_closed_immersion_instance (j : ι) : IsClosedImmersion (Sigma.ι X j) :=
  sigma_inclusion_is_closed_immersion X j

private theorem sigma_inclusion_is_closed_embedding {κ : Type u} (Y : κ → Scheme.{u})
    [HasCoproduct Y] (j : κ) (hc : IsClosed (Set.range ⇑(Sigma.ι Y j).base)) :
    Topology.IsClosedEmbedding ⇑(Sigma.ι Y j).base :=
  ⟨(Sigma.ι Y j).isOpenEmbedding.toIsEmbedding, hc⟩

theorem sigma_inclusion_is_quasi_compact (j : ι) : QuasiCompact (Sigma.ι X j) := by
  constructor
  intro U _ hU
  exact (sigma_inclusion_is_closed_embedding X j (sigma_inj_range_is_closed X j)).isCompact_preimage hU

instance sigma_inclusion_is_quasi_compact_instance (j : ι) : QuasiCompact (Sigma.ι X j) :=
  sigma_inclusion_is_quasi_compact X j

end Indexed

end ideal_sheaf_smooth_resolution
