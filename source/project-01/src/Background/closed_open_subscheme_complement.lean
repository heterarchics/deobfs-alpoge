import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

theorem closed_open_is_closed_immersion {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact hU)

end AlgebraicGeometry.Scheme.Opens

namespace ideal_sheaf_smooth_resolution

private theorem vanishing_ideal_subscheme_iso_open {X : Scheme} [IsReduced X]
    (C : X.Opens) (Z : Closeds X) (morphism_evaluation_at_points : (Z : Set X) = (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
  have h_max_is_closed : IsClosed (C : Set X) := by rw [← morphism_evaluation_at_points]; exact Z.2
  have : IsClosedImmersion C.ι :=
    IsClosedImmersion.of_isPreimmersion C.ι (by rw [C.range_ι]; exact h_max_is_closed)
  have h_ker_support_eq : ((Scheme.Hom.ker C.ι).support : Set X) = (Z : Set X) := by
    rw [Scheme.Hom.support_ker, C.range_ι, h_max_is_closed.closure_eq]
    exact morphism_evaluation_at_points.symm
  have h_subscheme_mem : (Scheme.Hom.ker C.ι).support = Z := TopologicalSpace.Closeds.ext h_ker_support_eq
  have h_homogeneous_in_set : Scheme.IdealSheafData.vanishingIdeal Z = (Scheme.Hom.ker C.ι).radical := by
    rw [← h_subscheme_mem]
    exact Scheme.IdealSheafData.vanishingIdeal_support
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    rw [h_homogeneous_in_set, Scheme.IdealSheafData.support_radical]
    exact h_subscheme_mem
  have hrange :
      Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (C : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact morphism_evaluation_at_points
  have hle : Scheme.Hom.ker C.ι ≤
      Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, h_homogeneous_in_set]
    exact Scheme.IdealSheafData.le_radical _
  let φ : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ C.toScheme :=
    IsClosedImmersion.lift C.ι (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι hle
  have hφ : φ ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι :=
    IsClosedImmersion.lift_fac _ _ hle
  have h_commute_4 : ∀ x, ⇑C.ι (⇑φ x) =
      ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x := by
    intro x
    rw [← hφ]
    simp
  have hinj : Function.Injective ⇑C.ι := C.ι.isOpenEmbedding.injective
  have hsurj : Function.Surjective ⇑φ := by
    intro y
    have hy : ⇑C.ι y ∈ Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
      rw [hrange, ← C.range_ι]
      exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [h_commute_4 x]
    exact hx
  have : IsPreimmersion (φ ≫ C.ι) := by rw [hφ]; infer_instance
  have : IsPreimmersion φ := IsPreimmersion.of_comp φ C.ι
  have : IsClosedImmersion φ :=
    IsClosedImmersion.of_isPreimmersion φ (by rw [hsurj.range_eq]; exact isClosed_univ)
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker φ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ]
    simp
  have : IsIso φ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr existence_of_differentiable_determinant_function
  exact ⟨asIso φ, hφ⟩

theorem closed_open_iso_vanishing_ideal_subscheme
    {X : Scheme} [IsReduced X] (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal
        (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι =
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subschemeι :=
  vanishing_ideal_subscheme_iso_open C _ rfl

def complement_open_ideal_sheaf_smooth_resolution {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) : X.Opens :=
  ⟨(C : Set X)ᶜ, hC.isOpen_compl⟩

@[simp]
theorem complement_open_carrier {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((complement_open_ideal_sheaf_smooth_resolution C hC : X.Opens) : Set X) = (C : Set X)ᶜ := rfl

theorem closed_open_and_complement_cover {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊔ complement_open_ideal_sheaf_smooth_resolution C hC = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sup, complement_open_carrier, TopologicalSpace.Opens.coe_top]
  exact Set.union_compl_self _

theorem closed_open_and_complement_disjoint {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊓ complement_open_ideal_sheaf_smooth_resolution C hC = ⊥ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, complement_open_carrier, TopologicalSpace.Opens.coe_bot]
  exact Set.inter_compl_self _

private theorem empty_scheme_morphisms_unique {W Y : Scheme} (hW : IsEmpty ↥W) (f g : W ⟶ Y) : f = g := by
  have := hW
  exact Limits.IsInitial.hom_ext isInitialOfIsEmpty f g

private theorem disjoint_opens_pullback_empty {X : Scheme} (C U : X.Opens)
    (h : Disjoint (C : Set X) (U : Set X)) :
    IsEmpty ↥(Limits.pullback C.ι U.ι) := by
  refine ⟨fun w => ?_⟩
  have h_nilpotent_5 : ⇑(Limits.pullback.fst C.ι U.ι ≫ C.ι) w
      = ⇑(Limits.pullback.snd C.ι U.ι ≫ U.ι) w :=
    congrArg (fun m : (Limits.pullback C.ι U.ι ⟶ X) => ⇑m w) Limits.pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_nilpotent_5
  have h1 : ⇑C.ι (⇑(Limits.pullback.fst C.ι U.ι) w) ∈ (C : Set X) := by
    rw [← C.range_ι]
    exact Set.mem_range_self _
  have h2 : ⇑U.ι (⇑(Limits.pullback.snd C.ι U.ι) w) ∈ (U : Set X) := by
    rw [← U.range_ι]
    exact Set.mem_range_self _
  rw [← h_nilpotent_5] at h2
  exact Set.disjoint_left.mp h h1 h2

private def bool_indexed_opens {X : Scheme} (C U : X.Opens) : Bool → X.Opens
  | true => C
  | false => U

private theorem bool_opens_cover {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    ∀ x : ↥X, ∃ (b : Bool) (y : ↥(bool_indexed_opens C U b).toScheme), ⇑(bool_indexed_opens C U b).ι y = x := by
  intro x
  have h : ((C : Set X) ∪ (U : Set X)) = (Set.univ : Set X) := by
    have h0 : ((C ⊔ U : X.Opens) : Set X) = ((⊤ : X.Opens) : Set X) := by rw [hsup]
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top] at h0
    exact h0
  have hx : x ∈ (C : Set X) ∪ (U : Set X) := by rw [h]; trivial
  rcases hx with hx | hx
  · have hx' : x ∈ Set.range ⇑C.ι := by rw [C.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨true, y, hy⟩
  · have hx' : x ∈ Set.range ⇑U.ι := by rw [U.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨false, y, hy⟩

private noncomputable def two_element_open_cover {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (bool_indexed_opens C U b).toScheme)
    (fun b => (bool_indexed_opens C U b).ι) (bool_opens_cover C U hsup)

private noncomputable def bool_opens_to_coprod_morphism {X : Scheme} (C U : X.Opens) :
    ∀ b : Bool, (bool_indexed_opens C U b).toScheme ⟶ (C.toScheme ⨿ U.toScheme)
  | true => Limits.coprod.inl
  | false => Limits.coprod.inr

private theorem coprod_gluing_condition {X : Scheme} (C U : X.Opens) (hinf : C ⊓ U = ⊥) :
    ∀ b b' : Bool,
      Limits.pullback.fst (bool_indexed_opens C U b).ι (bool_indexed_opens C U b').ι ≫ bool_opens_to_coprod_morphism C U b
        = Limits.pullback.snd (bool_indexed_opens C U b).ι (bool_indexed_opens C U b').ι ≫ bool_opens_to_coprod_morphism C U b' := by
  have h0 : ((C ⊓ U : X.Opens) : Set X) = ((⊥ : X.Opens) : Set X) := by rw [hinf]
  rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot] at h0
  have hdisj : Disjoint (C : Set X) (U : Set X) := Set.disjoint_iff_inter_eq_empty.mpr h0
  intro b b'
  cases b <;> cases b'
  · show Limits.pullback.fst U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    have h : Limits.pullback.fst U.ι U.ι = Limits.pullback.snd U.ι U.ι :=
      (cancel_mono U.ι).mp Limits.pullback.condition
    rw [h]
  · show Limits.pullback.fst U.ι C.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    exact empty_scheme_morphisms_unique (disjoint_opens_pullback_empty U C hdisj.symm) _ _
  · show Limits.pullback.fst C.ι U.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    exact empty_scheme_morphisms_unique (disjoint_opens_pullback_empty C U hdisj) _ _
  · show Limits.pullback.fst C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    have h : Limits.pullback.fst C.ι C.ι = Limits.pullback.snd C.ι C.ι :=
      (cancel_mono C.ι).mp Limits.pullback.condition
    rw [h]

private noncomputable def glue_to_coprod {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤)
    (hinf : C ⊓ U = ⊥) : X ⟶ (C.toScheme ⨿ U.toScheme) :=
  (two_element_open_cover C U hsup).glueMorphisms (bool_opens_to_coprod_morphism C U) (coprod_gluing_condition C U hinf)

theorem coprod_desc_iso_of_complementary_opens {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    IsIso (Limits.coprod.desc C.ι U.ι) := by
  have hC : C.ι ≫ glue_to_coprod C U hsup hinf = Limits.coprod.inl :=
    (two_element_open_cover C U hsup).ι_glueMorphisms (bool_opens_to_coprod_morphism C U) (coprod_gluing_condition C U hinf) true
  have hU : U.ι ≫ glue_to_coprod C U hsup hinf = Limits.coprod.inr :=
    (two_element_open_cover C U hsup).ι_glueMorphisms (bool_opens_to_coprod_morphism C U) (coprod_gluing_condition C U hinf) false
  refine ⟨⟨glue_to_coprod C U hsup hinf, ?_, ?_⟩⟩
  · apply Limits.coprod.hom_ext
    · rw [← Category.assoc, Limits.coprod.inl_desc, hC, Category.comp_id]
    · rw [← Category.assoc, Limits.coprod.inr_desc, hU, Category.comp_id]
  · apply (two_element_open_cover C U hsup).hom_ext
    have v_le_bound_expr : ∀ b : Bool,
        (bool_indexed_opens C U b).ι ≫ (glue_to_coprod C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι)
          = (bool_indexed_opens C U b).ι ≫ 𝟙 X := by
      intro b
      cases b
      · show U.ι ≫ (glue_to_coprod C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = U.ι ≫ 𝟙 X
        rw [← Category.assoc, hU, Limits.coprod.inr_desc, Category.comp_id]
      · show C.ι ≫ (glue_to_coprod C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = C.ι ≫ 𝟙 X
        rw [← Category.assoc, hC, Limits.coprod.inl_desc, Category.comp_id]
    exact v_le_bound_expr

theorem coprod_desc_iso_closed_complement {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    IsIso (Limits.coprod.desc C.ι (complement_open_ideal_sheaf_smooth_resolution C hC).ι) :=
  coprod_desc_iso_of_complementary_opens C (complement_open_ideal_sheaf_smooth_resolution C hC) (closed_open_and_complement_cover C hC) (closed_open_and_complement_disjoint C hC)

theorem complementary_opens_give_scheme_equiv {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    ∃ e : (C.toScheme ⨿ U.toScheme) ≅ X, e.hom = Limits.coprod.desc C.ι U.ι :=
  ⟨@asIso _ _ _ _ _ (coprod_desc_iso_of_complementary_opens C U hsup hinf), rfl⟩

theorem coprod_desc_iso_of_is_compl {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (Limits.coprod.desc U.ι V.ι) :=
  coprod_desc_iso_of_complementary_opens U V h.sup_eq_top h.inf_eq_bot

theorem is_compl_give_scheme_equiv {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : (U.toScheme ⨿ V.toScheme) ≅ X, e.hom = Limits.coprod.desc U.ι V.ι :=
  complementary_opens_give_scheme_equiv U V h.sup_eq_top h.inf_eq_bot

theorem is_compl_give_scheme_equiv_symm {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : X ≅ (U.toScheme ⨿ V.toScheme),
      e.inv = Limits.coprod.desc U.ι V.ι ∧ U.ι ≫ e.hom = Limits.coprod.inl ∧
        V.ι ≫ e.hom = Limits.coprod.inr := by
  obtain ⟨e, he⟩ := is_compl_give_scheme_equiv U V h
  refine ⟨e.symm, he, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inr_desc]

end ideal_sheaf_smooth_resolution
