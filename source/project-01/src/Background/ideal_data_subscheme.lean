import Mathlib
import Background.ideal_sheaf_localization_4
import Background.going_down_krull_dim
import Background.closed_open_subscheme_complement
import Background.open_immersion_section_bijectivity
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def ideal_data_of_open_subscheme {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    X.IdealSheafData :=
  (Scheme.Opens.ι W ≫ Z.subschemeι).ker

theorem ideal_data_of_open_subscheme_unfold {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    ideal_data_of_open_subscheme Z W = (Scheme.Opens.ι W ≫ Z.subschemeι).ker := rfl

theorem support_of_ideal_data_open {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (hW : IsClosed (W : Set Z.subscheme)) :
    ((ideal_data_of_open_subscheme Z W).support : Set X) = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
  have h_is_inducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_range : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_quasi_compact_17 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_is_inducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_range]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  have hcomp : ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base ∘ ⇑(Scheme.Opens.ι W).base := rfl
  have hrange : Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
    rw [hcomp, Set.range_comp, h_range]
  rw [ideal_data_of_open_subscheme_unfold, Scheme.Hom.support_ker]
  show closure (Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base)
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  rw [hrange]
  exact hclosed.closure_eq

private theorem iso_to_subscheme_of_closed_open {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    ∃ e : W.toScheme ⟶ (ideal_data_of_open_subscheme Z W).subscheme, IsIso e ∧
      e ≫ (ideal_data_of_open_subscheme Z W).subschemeι = Scheme.Opens.ι W ≫ Z.subschemeι := by
  have : IsClosedImmersion (Scheme.Opens.ι W) := W.closed_open_is_closed_immersion hW
  have : IsClosedImmersion (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have existence_of_differentiable_determinant_function : (Scheme.Opens.ι W ≫ Z.subschemeι).ker = (ideal_data_of_open_subscheme Z W).subschemeι.ker :=
    (Scheme.IdealSheafData.ker_subschemeι (ideal_data_of_open_subscheme Z W)).symm
  refine ⟨IsClosedImmersion.lift (ideal_data_of_open_subscheme Z W).subschemeι
      (Scheme.Opens.ι W ≫ Z.subschemeι) (le_of_eq existence_of_differentiable_determinant_function.symm), ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (Scheme.Opens.ι W ≫ Z.subschemeι)
    (ideal_data_of_open_subscheme Z W).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) existence_of_differentiable_determinant_function

theorem smooth_preserved_by_ideal_data_open {X S : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (g : X ⟶ S)
    [Smooth (Z.subschemeι ≫ g)] :
    Smooth ((ideal_data_of_open_subscheme Z W).subschemeι ≫ g) := by
  obtain ⟨e, he, hfac⟩ := iso_to_subscheme_of_closed_open Z W hW
  have := he
  have eval_homogeneous_scaling_integral_nullstellensatz : Smooth (Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  have h_forall_y_in_s1 : inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g
      = (ideal_data_of_open_subscheme Z W).subschemeι ≫ g := by
    rw [← Category.assoc (Scheme.Opens.ι W) Z.subschemeι g, ← hfac, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have key : Smooth (inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  rwa [h_forall_y_in_s1] at key

private theorem comap_as_pullback_kernel {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem comap_open_restriction_kernel {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [comap_as_pullback_kernel, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem open_image_preimage_eq {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem open_inclusion_app_injective {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Function.Injective (CommRingCat.Hom.hom ((Scheme.Opens.ι V).app O)) := by
  have hb := AlgebraicGeometry.IsOpenImmersion.open_immersion_app_le_bijective_open_immersion (Scheme.Opens.ι V) O
    (Scheme.Opens.ι V ⁻¹ᵁ O) le_rfl (open_image_preimage_eq V O h)
  rw [Scheme.Hom.app_eq_appLE]
  exact hb.1

private theorem kernel_of_restricted_morphism {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have h_subst_bound : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have term_znvzjw : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => term_znvzjw hx
  have h_zero_locus_prop : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [h_subst_bound]
    exact open_image_preimage_eq (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := AlgebraicGeometry.IsOpenImmersion.open_immersion_app_le_bijective_open_immersion (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (AlgebraicGeometry.IsOpenImmersion.open_immersion_app_le_bijective_open_immersion
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) h_subst_bound.le h_zero_locus_prop).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_subst_bound.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl h_subst_bound.le]
    exact AlgebraicGeometry.Scheme.Hom.appLE_congr_of_eq_morphism_3 (morphismRestrict_ι m V) _ _ _ _
  have hom_app_property : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) h_subst_bound.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← hom_app_property x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hom_app_property x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

theorem ideal_data_open_preimage_eq {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : (Z.subschemeι ⁻¹ᵁ U) ≤ W) :
    ideal_sheaf_data_restrict (ideal_data_of_open_subscheme Z W) U = ideal_sheaf_data_restrict Z U := by
  have h_is_inducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_range : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_quasi_compact_17 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun V _ hVc => ?_⟩
    refine h_is_inducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_range]
    exact hVc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_quasi_compact_3 : QuasiCompact ((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U) := inferInstance
  have quasi_compact_morphism : QuasiCompact (Z.subschemeι ∣_ U) := inferInstance
  rw [ideal_sheaf_data_restrict_eq_comap (ideal_data_of_open_subscheme Z W) U, ideal_sheaf_data_restrict_eq_comap Z U,
    comap_open_restriction_kernel (ideal_data_of_open_subscheme Z W) U,
    comap_open_restriction_kernel Z U]
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have h_affine_open_image : IsAffineOpen (Scheme.Opens.ι U ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι U)
  have hpre : Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι U).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) := hpre.ge
  have h_pow_le_2 : (Scheme.Opens.ι U ''ᵁ P.1) ≤ U := Scheme.Opens.ι_image_le ..
  have hmono : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ (Z.subschemeι ⁻¹ᵁ U) :=
    fun x hx => h_pow_le_2 hx
  have h_intro_var_21 : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ W := le_trans hmono hU
  have h_injective_6 := open_inclusion_app_injective W (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) h_intro_var_21
  have ring_hom_ker : RingHom.ker (CommRingCat.Hom.hom
        ((ideal_data_of_open_subscheme Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    have h1 := AlgebraicGeometry.Scheme.Hom.ker_apply (ideal_data_of_open_subscheme Z W).subschemeι
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_affine_open_image⟩
    have h2 := AlgebraicGeometry.Scheme.Hom.ker_apply (Scheme.Opens.ι W ≫ Z.subschemeι)
      ⟨Scheme.Opens.ι U ''ᵁ P.1, h_affine_open_image⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    rw [← h1, ← h2, ideal_data_of_open_subscheme_unfold]
  have log_bound : RingHom.ker (CommRingCat.Hom.hom
        ((ideal_data_of_open_subscheme Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    rw [ring_hom_ker]
    ext x
    have hfac : (CommRingCat.Hom.hom
          ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) x
        = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app
            (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1))))
          ((CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) x) := by
      show (CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1) ≫
        (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)))) x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [RingHom.mem_ker, hfac]
    constructor
    · intro hx
      exact h_injective_6 (hx.trans (map_zero _).symm)
    · intro hx
      exact (congrArg _ hx).trans (map_zero _)
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U) P,
    AlgebraicGeometry.Scheme.Hom.ker_apply (Z.subschemeι ∣_ U) P,
    kernel_of_restricted_morphism (ideal_data_of_open_subscheme Z W).subschemeι U P e,
    kernel_of_restricted_morphism Z.subschemeι U P e, log_bound]

private theorem presheaf_empty_is_subsingleton {Y : Scheme.{u}} (V : Y.Opens)
    (hV : V = ⊥) : Subsingleton ↥(Y.presheaf.obj (Opposite.op V)) := by
  have h : CategoryTheory.Limits.IsTerminal (Y.presheaf.obj (Opposite.op V)) :=
    Y.sheaf.isTerminalOfEqEmpty hV
  exact CommRingCat.subsingleton_of_isTerminal h

theorem ideal_data_open_disjoint_is_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U) :
    ideal_sheaf_data_restrict (ideal_data_of_open_subscheme Z W) U = ⊤ := by
  have hnot : ∀ y : (ideal_data_of_open_subscheme Z W).subscheme,
      (ideal_data_of_open_subscheme Z W).subschemeι.base y ∉ U := by
    intro y hy
    have hmem : (ideal_data_of_open_subscheme Z W).subschemeι.base y ∈ ((ideal_data_of_open_subscheme Z W).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    rw [support_of_ideal_data_open Z W hW] at hmem
    obtain ⟨w, hz_2, hw⟩ := hmem
    refine hU w hz_2 ?_
    rw [hw]
    exact hy
  have hempty : ∀ _y : ((ideal_data_of_open_subscheme Z W).subschemeι ⁻¹ᵁ U).toScheme, False := by
    intro y
    have h1 : (Scheme.Opens.ι ((ideal_data_of_open_subscheme Z W).subschemeι ⁻¹ᵁ U)).base y ∈
        ((ideal_data_of_open_subscheme Z W).subschemeι ⁻¹ᵁ U : Set (ideal_data_of_open_subscheme Z W).subscheme) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self y
    exact hnot _ h1
  have opens_trivial : ∀ O : (((ideal_data_of_open_subscheme Z W).subschemeι ⁻¹ᵁ U).toScheme).Opens, O = ⊥ := by
    intro O
    refine le_antisymm ?_ bot_le
    intro y _
    exact (hempty y).elim
  have h_quasi_compact_12 : QuasiCompact ((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U) := by
    refine ⟨fun O _ _ => ?_⟩
    have hE : (⇑((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U).base ⁻¹' O) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hempty y
    rw [hE]
    exact isCompact_empty
  rw [ideal_sheaf_data_restrict_eq_comap, comap_open_restriction_kernel (ideal_data_of_open_subscheme Z W) U]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have existence_of_differentiable_determinant_function : RingHom.ker (CommRingCat.Hom.hom
      (((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U).app V.1)) = ⊤ := by
    have := presheaf_empty_is_subsingleton
      (((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U) ⁻¹ᵁ V.1) (opens_trivial _)
    rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((ideal_data_of_open_subscheme Z W).subschemeι ∣_ U) V, existence_of_differentiable_determinant_function]
  simp

theorem exists_open_containing_point_in_closed_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (x : X)
    (hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ (Z.subschemeι ⁻¹ᵁ U) ≤ W := by
  have hind : Topology.IsInducing ⇑Z.subschemeι.base :=
    Z.subschemeι.isEmbedding.toIsInducing
  obtain ⟨t, ht, h_intro_22⟩ := hind.isOpen_iff.mp W.isOpen
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · have hwt : w ∈ ⇑Z.subschemeι.base ⁻¹' t := by
      rw [h_intro_22]
      exact hw
    exact hwt
  · intro y hy
    have hy' : y ∈ ⇑Z.subschemeι.base ⁻¹' t := hy
    rw [h_intro_22] at hy'
    exact hy'

theorem exists_open_separating_closed_subscheme_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (x : X)
    (hx : x ∉ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U := by
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  refine ⟨⟨(⇑Z.subschemeι.base '' (W : Set Z.subscheme))ᶜ, hclosed.isOpen_compl⟩, hx, ?_⟩
  intro w hw hmem
  exact hmem ⟨w, hw, rfl⟩

private theorem ker_eq_under_preimage_le_opens {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (V : X.Opens) (hVW : (Z.subschemeι ⁻¹ᵁ V) ≤ W) :
    RingHom.ker (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V))
      = RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V)) := by
  have h_injective_6 := open_inclusion_app_injective W (Z.subschemeι ⁻¹ᵁ V) hVW
  ext a
  have hfac : (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V)) a
      = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V)))
        ((CommRingCat.Hom.hom (Z.subschemeι.app V)) a) := by
    show (CommRingCat.Hom.hom (Z.subschemeι.app V ≫
      (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  simp only [RingHom.mem_ker, hfac]
  constructor
  · intro ha
    exact h_injective_6 (ha.trans (map_zero _).symm)
  · intro ha
    exact (congrArg _ ha).trans (map_zero _)

private theorem ideal_span_localizes_to_nonzero_divisor {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (left_kernel_of_one_minus_eps : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := J.map_ideal_basicOpen U s
  rw [left_kernel_of_one_minus_eps, Ideal.map_span, Set.image_singleton] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem one_eq_zero_on_empty_open {Y : Scheme.{u}} (V : Y.Opens) (hV : V = ⊥) :
    (1 : Γ(Y, V)) = 0 := by
  have := presheaf_empty_is_subsingleton V hV
  exact Subsingleton.elim _ _

theorem closed_subscheme_preserves_locally_principal {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme))
    (morphism_evaluation_at_points : locally_principal_ideal Z) : locally_principal_ideal (ideal_data_of_open_subscheme Z W) := by
  have h_is_inducing : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have h_range : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have h_quasi_compact_17 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine h_is_inducing.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, h_range]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have h_finite_set_2 : ∀ V : X.affineOpens, (Z.subschemeι ⁻¹ᵁ V.1) ≤ W →
      (ideal_data_of_open_subscheme Z W).ideal V = Z.ideal V := by
    intro V hVW
    have h2 : RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V.1)) = Z.ideal V := by
      rw [← AlgebraicGeometry.Scheme.Hom.ker_apply Z.subschemeι V,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [ideal_data_of_open_subscheme_unfold, AlgebraicGeometry.Scheme.Hom.ker_apply, ker_eq_under_preimage_le_opens Z W V.1 hVW, h2]
  have h_affine_opens : ∀ V : X.affineOpens,
      ((Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ V.1) = ⊥ → (ideal_data_of_open_subscheme Z W).ideal V = ⊤ := by
    intro V hbot
    rw [ideal_data_of_open_subscheme_unfold, AlgebraicGeometry.Scheme.Hom.ker_apply, Ideal.eq_top_iff_one,
      RingHom.mem_ker, map_one]
    exact one_eq_zero_on_empty_open _ hbot
  intro x
  by_cases hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨N, h_alpha_coord_eq, h_factorial_bound⟩ := exists_open_containing_point_in_closed_image Z W x hx
    obtain ⟨U₁, f₁, h_gaussian_emb, hf₁, h_gaussian⟩ := morphism_evaluation_at_points x
    have hU₁ : IsAffineOpen U₁.1 := U₁.2
    obtain ⟨s, hsN, hxs⟩ := hU₁.exists_basicOpen_le (⟨x, h_alpha_coord_eq⟩ : ↥N) h_gaussian_emb
    obtain ⟨f, hf, hZU⟩ := ideal_span_localizes_to_nonzero_divisor Z U₁ s f₁ hf₁ h_gaussian
    have hVW : (Z.subschemeι ⁻¹ᵁ (X.basicOpen s)) ≤ W := fun v ratio_le_sum_cross => h_factorial_bound (hsN ratio_le_sum_cross)
    refine ⟨⟨X.basicOpen s, hU₁.basicOpen s⟩, f, hxs, hf, ?_⟩
    exact (h_finite_set_2 ⟨X.basicOpen s, hU₁.basicOpen s⟩ hVW).trans hZU
  · obtain ⟨N, h_alpha_coord_eq, h_open_separating⟩ := exists_open_separating_closed_subscheme_image Z W hW x hx
    obtain ⟨U₀, h_neighborhood_2⟩ : ∃ U₀ : X.affineOpens, x ∈ U₀.1 := by
      have hx' : x ∈ (⊤ : X.Opens) := Set.mem_univ x
      rw [← iSup_affineOpens_eq_top X] at hx'
      obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
      exact ⟨U₀, hU₀⟩
    have hU₀ : IsAffineOpen U₀.1 := U₀.2
    obtain ⟨s, hsN, hxs⟩ := hU₀.exists_basicOpen_le (⟨x, h_alpha_coord_eq⟩ : ↥N) h_neighborhood_2
    refine ⟨⟨X.basicOpen s, hU₀.basicOpen s⟩, 1, hxs, one_mem _, ?_⟩
    have hbot : (Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro w hw
      have exists_lift_with_decomposition : Z.subschemeι.base ((Scheme.Opens.ι W).base w) ∈ X.basicOpen s := hw
      have hmem : (Scheme.Opens.ι W).base w ∈ (W : Set Z.subscheme) := by
        rw [← Scheme.Opens.range_ι W]
        exact ⟨w, rfl⟩
      exact absurd (hsN exists_lift_with_decomposition) (h_open_separating _ hmem)
    rw [Ideal.span_singleton_one]
    exact h_affine_opens ⟨X.basicOpen s, hU₀.basicOpen s⟩ hbot

theorem image_of_closed_subscheme_is_closed {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
  Z.subschemeι.isClosedEmbedding.isClosedMap _ hW

def union_of_irreducible_components_in_set {Y : Scheme.{u}} (S : Set ↥Y) : Set ↥Y :=
  ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S}

theorem mem_union_irreducible_components_iff {Y : Scheme.{u}} (S : Set ↥Y) (y : ↥Y) :
    y ∈ union_of_irreducible_components_in_set S ↔ ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ T ⊆ S := by
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

def pullback_irreducible_components {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) : Set ↥Y :=
  union_of_irreducible_components_in_set (⇑f.base ⁻¹' S)

theorem pullback_irreducible_components_as_union {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) :
    pullback_irreducible_components f S = ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ ⇑f.base '' T ⊆ S} := by
  unfold pullback_irreducible_components union_of_irreducible_components_in_set
  apply congrArg Set.sUnion
  ext T
  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]

theorem mem_pullback_irreducible_components_iff {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) (y : ↥Y) :
    y ∈ pullback_irreducible_components f S ↔
      ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ ⇑f.base '' T ⊆ S := by
  rw [pullback_irreducible_components_as_union]
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

private theorem irreducible_component_eq_of_open_components
    {Y : Scheme.{u}} (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T)
    {T' : Set ↥Y} (hT' : T' ∈ irreducibleComponents ↥Y) {y z : ↥Y}
    (hz : z ∈ irreducibleComponent y) (hz_in_prime_comp : z ∈ T') :
    irreducibleComponent y ⊆ T' := by
  have hCopen : IsOpen (irreducibleComponent y) :=
    hY _ (irreducibleComponent_mem_irreducibleComponents y)
  have h_max_is_closed : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hsub : T' ⊆ irreducibleComponent y := by
    by_contra hcon
    obtain ⟨w, h_mem_diff, h_cont_diff_12⟩ := Set.not_subset.mp hcon
    obtain ⟨v, -, hv1, global_presentation_existence_conjecture_trivial⟩ := hT'.1.2 (irreducibleComponent y) (irreducibleComponent y)ᶜ
      hCopen h_max_is_closed.isOpen_compl ⟨z, hz_in_prime_comp, hz⟩ ⟨w, h_mem_diff, h_cont_diff_12⟩
    exact global_presentation_existence_conjecture_trivial hv1
  exact hT'.2 isIrreducible_irreducibleComponent hsub

theorem union_irreducible_components_clopen {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsClopen (union_of_irreducible_components_in_set S) := by
  have hopen : IsOpen (union_of_irreducible_components_in_set S) := by
    show IsOpen (⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S})
    exact isOpen_sUnion fun T hT => hY T hT.1
  have hclosed : IsClosed (union_of_irreducible_components_in_set S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, ?_, hY _ (irreducibleComponent_mem_irreducibleComponents y),
      mem_irreducibleComponent⟩
    intro z hz h_witness_7
    obtain ⟨T', hT', hz_in_prime_comp, hTS⟩ := (mem_union_irreducible_components_iff S z).mp h_witness_7
    exact hy ((mem_union_irreducible_components_iff S y).mpr
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y,
        mem_irreducibleComponent,
        fun a ha => hTS (irreducible_component_eq_of_open_components hY hT' hz hz_in_prime_comp ha)⟩)
  constructor <;> assumption

theorem union_irreducible_components_open {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsOpen (union_of_irreducible_components_in_set S) :=
  (union_irreducible_components_clopen hY S).isOpen

theorem pullback_irreducible_components_clopen {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsClopen (pullback_irreducible_components f S) :=
  union_irreducible_components_clopen hY _

theorem pullback_irreducible_components_open {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsOpen (pullback_irreducible_components f S) :=
  (pullback_irreducible_components_clopen hY f S).isOpen

private theorem existence_of_maximal_irreducible_component_at_point {Y : Scheme.{u}} (x : ↥Y)
    (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set ↥Y, IsIrreducible G ∧ x ∈ G ∧
      ∀ S : Set ↥Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _
        hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have neg_varpi_le_xi : closure ({ξ} : Set ↥Y) = closure S := hξ
    have h_contain : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [neg_varpi_le_xi]
      exact subset_closure hxS
    have h_in_base_range : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr h_contain
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr h_in_base_range)
    intro z hz
    apply h2
    rw [neg_varpi_le_xi]
    exact subset_closure hz

private theorem noetherian_local_irreducible_connectivity {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ,
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, intertwining_structured_decomposition_partition_2⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 intertwining_structured_decomposition_partition_2
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_,
      mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem smooth_irreducible_components_are_open {Y : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x h_prod_ne_zero
  obtain ⟨G, h_group_existence, h_g_def, h_remainder_27⟩ :=
    existence_of_maximal_irreducible_component_at_point x (smooth_map_stalk_domain p x)
  have subordinate_pair_2 : G ⊆ T := hT.2 h_group_existence (h_remainder_27 T hT.1 h_prod_ne_zero)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have h_x_in_u : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, h_witness_83, hxW, h_irreducible_conn⟩ := noetherian_local_irreducible_connectivity (⟨x, h_x_in_u⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W h_witness_83, ⟨⟨x, h_x_in_u⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, irreducible_map, hxC, h_c_exists_2⟩ := h_irreducible_conn y' hy'
  have h_zero_locus_prop : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    irreducible_map.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, h_x_in_u⟩, hxC, rfl⟩
  exact subordinate_pair_2 (h_remainder_27 _ h_zero_locus_prop hxim ⟨y', h_c_exists_2, rfl⟩)

theorem smooth_preimage_clopen {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsClopen (pullback_irreducible_components f S) :=
  pullback_irreducible_components_clopen (fun T hT => smooth_irreducible_components_are_open p T hT) f S

theorem smooth_preimage_is_open {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsOpen (pullback_irreducible_components f S) :=
  (smooth_preimage_clopen p f S).isOpen

private theorem bijective_ring_hom_preserves_nonzero_divisors {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem opens_image_of_top_equals_preimage {X : Scheme.{u}} (V A : X.Opens) (mem_v_all : A ≤ V) :
    X.homOfLE mem_v_all ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have centralizer_adjoin_approx : X.homOfLE mem_v_all ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have existence_special_eigenvector : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE mem_v_all).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) centralizer_adjoin_approx
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE mem_v_all).base
      = ⇑(Scheme.Opens.ι A).base := funext existence_special_eigenvector
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← existence_special_eigenvector w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE mem_v_all).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have h_z_in_analytic : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at h_z_in_analytic
    obtain ⟨z', ⟨w, hw⟩, z_decomposition⟩ := h_z_in_analytic
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans z_decomposition

private theorem preimage_of_affine_open_is_affine_open {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (mem_v_all : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE mem_v_all ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE mem_v_all)
  rwa [opens_image_of_top_equals_preimage V A mem_v_all] at h1

private theorem ideal_sheaf_comap_ideal_map_formula {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (h_intro_var_36 : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst h_intro_var_36
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [comap_open_restriction_kernel K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    kernel_of_restricted_morphism K.subschemeι V P e, h1]

private theorem comap_preserves_ideal_sheaf_condition {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : locally_principal_ideal K) (V : X.Opens) :
    locally_principal_ideal (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, h_affine_open_3, hf₁, h_local_section⟩ := hK ((Scheme.Opens.ι V).base x)
  have h_base_in_image : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, h_basic_open, unique_derivation_implies_homogeneous_irreducibility⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, h_base_in_image⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) h_affine_open_3
  obtain ⟨f, hf, h_nonzero_divisor⟩ := ideal_span_localizes_to_nonzero_divisor K U₁ s f₁ hf₁ h_local_section
  have mem_v_all : X.basicOpen s ≤ V := le_trans h_basic_open (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    preimage_of_affine_open_is_affine_open V (X.basicOpen s) (U₁.2.basicOpen s) mem_v_all
  have basic_open_image : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    open_image_preimage_eq V (X.basicOpen s) mem_v_all
  have hbij := AlgebraicGeometry.IsOpenImmersion.open_immersion_app_le_bijective_open_immersion (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl basic_open_image
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, unique_derivation_implies_homogeneous_irreducibility, ?_, ?_⟩
  · exact bijective_ring_hom_preserves_nonzero_divisors _ hbij hf
  · rw [ideal_sheaf_comap_ideal_map_formula K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl basic_open_image, h_nonzero_divisor, Ideal.map_span, Set.image_singleton]

theorem restriction_preserves_ideal_sheaf_condition {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : normalized_blowup π Z) (U : X.Opens) :
    normalized_blowup (π ∣_ U) (ideal_sheaf_data_restrict Z U) := by
  have hcomap : (ideal_sheaf_data_restrict Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact comap_preserves_ideal_sheaf_condition (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : locally_principal_ideal (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← ideal_sheaf_data_restrict_eq_comap]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz, IsOpenImmersion.lift_fac]

private theorem bijective_ring_hom_principal_ideal_preimage {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (hψ : Function.Bijective ψ) (t : S) (ht : t ∈ nonZeroDivisors S) :
    ∃ u : R, u ∈ nonZeroDivisors R ∧ Ideal.comap ψ (Ideal.span {t}) = Ideal.span {u} := by
  obtain ⟨u, hu⟩ := hψ.2 t
  obtain ⟨flat_subproperty_from_valuation_separation, height_of_pair_u_one⟩ := mem_nonZeroDivisors_iff.mp ht
  refine ⟨u, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      have h' : t * ψ a = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := flat_subproperty_from_valuation_separation (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
    · intro a ha
      have h' : ψ a * t = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := height_of_pair_u_one (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
  · refine le_antisymm ?_ ?_
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', rfl⟩ := hψ.2 c
      rw [Ideal.mem_span_singleton]
      refine ⟨c', hψ.1 ?_⟩
      rw [map_mul, hu]
      exact hc
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hu]
      exact Ideal.mem_span_singleton_self t

private theorem iso_hom_inv_base_id {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (x : A) :
    (inv φ).base (φ.base x) = x := by
  have h2 : (φ ≫ inv φ).base x = (𝟙 A : A ⟶ A).base x := by rw [IsIso.hom_inv_id]
  exact h2

private theorem iso_inv_hom_base_id {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (y : B) :
    φ.base ((inv φ).base y) = y := by
  have h2 : (inv φ ≫ φ).base y = (𝟙 B : B ⟶ B).base y := by rw [IsIso.inv_hom_id]
  exact h2

private theorem open_immersion_preimage_affine_open {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (O : Y.Opens) (hO : IsAffineOpen O)
    (hle : O ≤ Scheme.Hom.opensRange f) : IsAffineOpen (f ⁻¹ᵁ O) := by
  have : IsOpenImmersion (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) := inferInstance
  have hr : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
      = Set.range ⇑(Scheme.Opens.ι O).base := by
    have h1 : Set.range ⇑(Scheme.Opens.ι O).base = (O : Set Y) := Scheme.Opens.range_ι O
    have h2 : ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
        = ⇑f.base ∘ ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := rfl
    rw [h1, h2, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (fun y hy => hle hy)
  have e := IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) (Scheme.Opens.ι O) hr
  have : IsAffine O.toScheme := hO
  have : IsOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) := inferInstance
  have h_zero_locus_prop : (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) ''ᵁ (⊤ : O.toScheme.Opens) = f ⁻¹ᵁ O := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨y, -, rfl⟩
      have h3 : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base = ((f ⁻¹ᵁ O) : Set A) :=
        Scheme.Opens.range_ι (f ⁻¹ᵁ O)
      have h4 : (Scheme.Opens.ι (f ⁻¹ᵁ O)).base ((inv e.hom).base y)
          ∈ Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := ⟨(inv e.hom).base y, rfl⟩
      rw [h3] at h4
      exact h4
    · intro z hz
      refine ⟨e.hom.base (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)), trivial, ?_⟩
      exact congrArg (fun w : ↥(f ⁻¹ᵁ O) => (w : ↥A))
        (iso_hom_inv_base_id e.hom (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)))
  have htop : IsAffineOpen (⊤ : O.toScheme.Opens) := isAffineOpen_top _
  have hres := htop.image_of_isOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O))
  rwa [h_zero_locus_prop] at hres

private theorem iso_comap_ideal_sheaf_equals_ker {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] : K.comap φ = (K.subschemeι ≫ inv φ).ker := by
  have h_nilpotent_5 : (K.subschemeι ≫ inv φ) ≫ φ = 𝟙 K.subscheme ≫ K.subschemeι := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hfst := Limits.pullback.lift_fst (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_nilpotent_5
  have hsnd := Limits.pullback.lift_snd (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_nilpotent_5
  have : IsIso (Limits.pullback.lift (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) h_nilpotent_5) := by
    refine ⟨⟨Limits.pullback.snd φ K.subschemeι, hsnd, ?_⟩⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc, ← Limits.pullback.condition,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsnd, Category.comp_id, Category.id_comp]
  rw [comap_as_pullback_kernel φ K, ← hfst, Scheme.Hom.ker_comp_of_isIso]

private theorem ideal_comap_iso_eq_comap_ring_hom {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] (P : A.affineOpens) (Q : B.Opens) (h_affine_open_image : IsAffineOpen Q)
    (prime_le_pb : Q ≤ inv φ ⁻¹ᵁ P.1) (hQ : inv φ ⁻¹ᵁ P.1 = Q) :
    (K.comap φ).ideal P
      = Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) P.1 Q prime_le_pb))
          (K.ideal ⟨Q, h_affine_open_image⟩) := by
  subst hQ
  have : QuasiCompact (K.subschemeι ≫ inv φ) := inferInstance
  have happ : Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) prime_le_pb = (inv φ).app P.1 :=
    (Scheme.Hom.app_eq_appLE (inv φ)).symm
  have hfac : ∀ a, (CommRingCat.Hom.hom ((K.subschemeι ≫ inv φ).app P.1)) a
      = (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1)))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) prime_le_pb)) a) := by
    intro a
    rw [happ]
    show (CommRingCat.Hom.hom ((inv φ).app P.1 ≫ K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have h_ideal_6 : K.ideal ⟨inv φ ⁻¹ᵁ P.1, h_affine_open_image⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι ⟨inv φ ⁻¹ᵁ P.1, h_affine_open_image⟩,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [iso_comap_ideal_sheaf_equals_ker K φ,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ≫ inv φ) P, h_ideal_6]
  refine Ideal.ext fun a => ?_
  constructor
  · intro ha
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [← hfac a]
    exact RingHom.mem_ker.mp ha
  · intro ha
    refine RingHom.mem_ker.mpr ?_
    rw [hfac a]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)

private theorem ideal_sheaf_data_comap_iso_preserves_property {A B : Scheme.{u}} (K : B.IdealSheafData)
    (hK : locally_principal_ideal K) (φ : A ⟶ B) [IsIso φ] :
    locally_principal_ideal (K.comap φ) := by
  intro x
  obtain ⟨O, t, h_x_ne_zero, ht, h_k_prop⟩ := hK (φ.base x)
  have hsurj : O.1 ≤ Scheme.Hom.opensRange φ := by
    intro y _
    exact ⟨(inv φ).base y, iso_inv_hom_base_id φ y⟩
  have h_pullback_affine : IsAffineOpen (φ ⁻¹ᵁ O.1) :=
    open_immersion_preimage_affine_open φ O.1 O.2 hsurj
  have hpre : inv φ ⁻¹ᵁ (φ ⁻¹ᵁ O.1) = O.1 := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy' : φ.base ((inv φ).base y) ∈ O.1 := hy
      rwa [iso_inv_hom_base_id φ y] at hy'
    · intro y hy
      show φ.base ((inv φ).base y) ∈ O.1
      rw [iso_inv_hom_base_id φ y]
      exact hy
  have h_zero_locus_prop : inv φ ''ᵁ O.1 = φ ⁻¹ᵁ O.1 := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      show φ.base ((inv φ).base z) ∈ O.1
      rw [iso_inv_hom_base_id φ z]
      exact hz
    · intro y hy
      exact ⟨φ.base y, hy, iso_hom_inv_base_id φ y⟩
  have : IsOpenImmersion (inv φ) := inferInstance
  have hbij := AlgebraicGeometry.IsOpenImmersion.open_immersion_app_le_bijective_open_immersion (inv φ)
    (φ ⁻¹ᵁ O.1) O.1 hpre.ge h_zero_locus_prop
  obtain ⟨u, hu, h_deformation⟩ := bijective_ring_hom_principal_ideal_preimage
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) (φ ⁻¹ᵁ O.1) O.1 hpre.ge)) hbij t ht
  refine ⟨⟨φ ⁻¹ᵁ O.1, h_pullback_affine⟩, u, h_x_ne_zero, hu, ?_⟩
  rw [ideal_comap_iso_eq_comap_ring_hom K φ ⟨φ ⁻¹ᵁ O.1, h_pullback_affine⟩ O.1 O.2 hpre.ge hpre, h_k_prop, h_deformation]

private theorem ideal_sheaf_data_comap_open_immersion_preserves_property {A Y : Scheme.{u}}
    (K : Y.IdealSheafData) (hK : locally_principal_ideal K) (f : A ⟶ Y) [IsOpenImmersion f] :
    locally_principal_ideal (K.comap f) := by
  have h1 : (K.comap (Scheme.Opens.ι f.opensRange)).comap f.isoOpensRange.hom = K.comap f := by
    rw [← Scheme.IdealSheafData.comap_comp, f.isoOpensRange_hom_ι]
  rw [← h1]
  exact ideal_sheaf_data_comap_iso_preserves_property (K.comap (Scheme.Opens.ι f.opensRange))
    (comap_preserves_ideal_sheaf_condition K hK f.opensRange) f.isoOpensRange.hom

theorem pullback_snd_preserves_property {X X' V : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : normalized_blowup π Z) (j : V ⟶ X) [IsOpenImmersion j] :
    normalized_blowup (Limits.pullback.snd π j) (Z.comap j) := by
  obtain ⟨h_locally_principal_4, huniv⟩ := h
  refine ⟨?_, ?_⟩
  · have hcomp : (Z.comap j).comap (Limits.pullback.snd π j)
        = (Z.comap π).comap (Limits.pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [hcomp]
    exact ideal_sheaf_data_comap_open_immersion_preserves_property (Z.comap π) h_locally_principal_4
      (Limits.pullback.fst π j)
  · intro W g hg
    have hg' : locally_principal_ideal (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨m, hm, h_univ_bound⟩ := huniv W (g ≫ j) hg'
    refine ⟨Limits.pullback.lift m g hm, Limits.pullback.lift_snd m g hm, ?_⟩
    intro k hk
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine h_univ_bound _ ?_
      show (k ≫ Limits.pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk]
    · rw [Limits.pullback.lift_snd]
      exact hk

end ideal_sheaf_smooth_resolution

end
