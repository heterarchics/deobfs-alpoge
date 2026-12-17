import Mathlib
import Background.blowup_factorization
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def difference_opens {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem difference_opens_coe {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((difference_opens F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def difference_morphism {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (difference_opens F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι

theorem difference_morphism_eq {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    difference_morphism F T = Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι := rfl

def difference_ideal_sheaf {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (difference_morphism F T).ker

theorem difference_ideal_sheaf_eq {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    difference_ideal_sheaf F T = (difference_morphism F T).ker := rfl

theorem difference_commutes_with_comap {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    complement_support_inclusion_morphism π Z D = difference_morphism (Z.comap π) (D.comap π) := rfl

theorem difference_ideal_commutes_with_comap {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism π Z D = difference_ideal_sheaf (Z.comap π) (D.comap π) := rfl

private theorem difference_morphism_range {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(difference_morphism F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (difference_opens F T) p ∈
        ((difference_opens F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [difference_opens_coe] at hp
    show T.subschemeι (Scheme.Opens.ι (difference_opens F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((difference_opens F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [difference_opens_coe]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (difference_opens F T) p) = T.subschemeι q
    rw [hp]

theorem difference_quasi_compact_localize {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.Opens) :
    QuasiCompact (difference_morphism (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (difference_opens (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V)) ≫
      (ideal_sheaf_data_restrict T V).subschemeι)
  have h_range_subset : Set.range ⇑(difference_morphism (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [difference_morphism_range, ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.comap_support_iff]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have h_upper_bound_3 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have log_bound_2 : IsCompact (⇑(difference_morphism F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo h_upper_bound_3
  have h_zero_locus_prop : IsCompact (⇑(difference_morphism F T) ''
      (⇑(difference_morphism F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := log_bound_2.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, difference_morphism_range] at h_zero_locus_prop
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact h_zero_locus_prop
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have h_aux_5 : IsCompact (⇑(difference_morphism (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V)) ''
      (⇑(difference_morphism (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, h_range_subset]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr h_aux_5

private theorem subset_affine_open_is_compact {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem noetherian_local_compact {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => subset_affine_open_is_compact i.2 hS⟩

private theorem subset_of_compact_is_compact {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => noetherian_local_compact y
  choose V hVopen hs_witness hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, hs_witness y⟩)
  have q_exists : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [q_exists]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem difference_quasi_compact_noetherian {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (difference_morphism F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι)
  have h_aux_5 : IsCompact (⇑(difference_morphism F T) '' (⇑(difference_morphism F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, difference_morphism_range]
    exact subset_of_compact_is_compact hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr h_aux_5

theorem difference_quasi_compact_noetherian_space {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (difference_morphism F T) := by
  have h_next_component := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι)
  have : NoetherianSpace ((difference_opens F T).toScheme) :=
    h_next_component.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem comap_id_eq_self_ideal_sheaf_smooth_resolution {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem ker_eq_of_opens_eq {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem ker_comap_eq_restrict_ker {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (ker_eq_of_opens_eq _ _).symm
  simp
  exact comap_id_eq_self_ideal_sheaf_smooth_resolution _

private theorem quasi_compact_of_eq {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem ker_le_of_quasi_compact_comp {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem ker_eq_of_mutual_factorization {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (boolean_component_weight : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := boolean_component_weight
  have h1 : QuasiCompact (a ≫ v) := quasi_compact_of_eq ha hu
  have h2 : QuasiCompact (b ≫ u) := quasi_compact_of_eq hb boolean_component_weight
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact ker_le_of_quasi_compact_comp b u
  · rw [← ha]
    exact ker_le_of_quasi_compact_comp a v

private theorem scheme_morphisms_eq_on_points {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem ideal_sheaf_data_mem_iff_not_support {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((difference_opens F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [difference_opens_coe]
  exact Iff.rfl

private theorem ideal_sheaf_comap_restrict_iso {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have existence_of_differentiable_determinant_function : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← ker_comap_eq_restrict_ker,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) existence_of_differentiable_determinant_function.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) existence_of_differentiable_determinant_function.ge, by simp⟩⟩

private theorem ideal_sheaf_restrict_comap_exists {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (difference_opens (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (difference_morphism F T ⁻¹ᵁ V).toScheme,
      a ≫ (difference_morphism F T ∣_ V) = difference_morphism (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := ideal_sheaf_comap_restrict_iso T V
  have h_moller : (Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = difference_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, difference_morphism_eq (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have range_comap_opens : Set.range ⇑(Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (difference_opens F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, ideal_sheaf_data_mem_iff_not_support]
    have hx : Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((difference_opens (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (difference_morphism (F.comap V.ι) (T.comap V.ι) x) := scheme_morphisms_eq_on_points h_moller x
    rw [key]
    intro hcon
    refine (ideal_sheaf_data_mem_iff_not_support (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.comap_support_iff]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (difference_opens (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (difference_opens F T).toScheme,
      c ≫ Scheme.Opens.ι (difference_opens F T)
        = Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (difference_opens F T))
      (Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) range_comap_opens, by simp⟩
  have hc' : c ≫ difference_morphism F T
      = difference_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (difference_opens F T)) ≫ T.subschemeι
        = difference_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact h_moller
    rw [difference_morphism_eq F T, ← Category.assoc]
    exact h0
  have range_c_nonempty : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show difference_morphism F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : difference_morphism F T (c x)
        = V.ι (difference_morphism (F.comap V.ι) (T.comap V.ι) x) := scheme_morphisms_eq_on_points hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (difference_opens (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (difference_morphism F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V)) c range_c_nonempty, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem ideal_sheaf_comap_restrict_exists {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (difference_morphism F T ⁻¹ᵁ V).toScheme ⟶
        (difference_opens (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ difference_morphism (F.comap V.ι) (T.comap V.ι) = difference_morphism F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := ideal_sheaf_comap_restrict_iso T V
  have h_range : Set.range ⇑(Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (difference_opens F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) y
        ∈ ((difference_morphism F T ⁻¹ᵁ V : ((difference_opens F T).toScheme).Opens) :
            Set ↥((difference_opens F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (difference_morphism F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (difference_opens F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (difference_opens F T)) h_range, by simp⟩
  have h_range_composition : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, ideal_sheaf_data_mem_iff_not_support, SetLike.mem_coe,
      Scheme.IdealSheafData.comap_support_iff]
    have hy : Scheme.Opens.ι (difference_opens F T)
          (Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) y)
        ∈ ((difference_opens F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (difference_opens F T)
            (Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        scheme_morphisms_eq_on_points hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        scheme_morphisms_eq_on_points (morphismRestrict_ι T.subschemeι V) (w y)
      have eval_rename_sum_inr_eq_aeval_map : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (difference_opens F T)
              (Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) y) :=
        scheme_morphisms_eq_on_points hw y
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    rw [key]
    exact (ideal_sheaf_data_mem_iff_not_support F T _).mp hy
  obtain ⟨b, corollary_Q⟩ : ∃ b : (difference_morphism F T ⁻¹ᵁ V).toScheme ⟶
      (difference_opens (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (difference_opens (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) h_range_composition, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (difference_morphism F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (difference_opens F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, difference_morphism_eq (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, corollary_Q, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem ideal_sheaf_restrict_commutes {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.Opens) :
    ideal_sheaf_data_restrict (difference_ideal_sheaf F T) V = difference_ideal_sheaf (ideal_sheaf_data_restrict F V) (ideal_sheaf_data_restrict T V) := by
  have h_quasi_compact_15 := difference_quasi_compact_localize F T V
  rw [ideal_sheaf_data_restrict_eq_comap, difference_ideal_sheaf_eq, ker_comap_eq_restrict_ker, difference_ideal_sheaf_eq]
  obtain ⟨a, ha⟩ := ideal_sheaf_restrict_comap_exists F T V
  obtain ⟨b, hb⟩ := ideal_sheaf_comap_restrict_exists F T V
  exact ker_eq_of_mutual_factorization _ _ inferInstance h_quasi_compact_15 b a hb ha

private theorem basic_open_mem_iff_not_in_prime {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem support_compl_eq_basic_open {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem opens_image_preimage_le {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem section_vanishing_eq_of_opens_eq {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem presheaf_map_basic_open_eq_zero_iff {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, boolean_component_weight⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [boolean_component_weight]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem ideal_sheaf_subscheme_ker_eq_ideal {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem colon_ideal_membership_iff_pow_mul {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (difference_ideal_sheaf F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have h_pullback_affine : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have h_reg : Scheme.Opens.ι (difference_opens F T) ''ᵁ
        (Scheme.Opens.ι (difference_opens F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, support_compl_eq_basic_open F V t ht, Scheme.preimage_basicOpen]
  have jacobian_eq : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (difference_opens F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (difference_opens F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (opens_image_preimage_le (difference_opens F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact section_vanishing_eq_of_opens_eq h_reg _ _ z
  have hS : f ∈ (difference_ideal_sheaf F T).ideal V ↔ ((difference_morphism F T).app V.1).hom f = 0 := by
    rw [difference_ideal_sheaf_eq, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← ideal_sheaf_subscheme_ker_eq_ideal T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (difference_opens F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [jacobian_eq ((T.subschemeι.app V.1).hom f),
      presheaf_map_basic_open_eq_zero_iff h_pullback_affine ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem colon_ideal_eq_of_factorization {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (h_bilinear_action : T.ideal V = Ideal.span {t} * J)
    (left_kernel_of_one_minus_eps : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (difference_ideal_sheaf F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have h_equiv : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine left_kernel_of_one_minus_eps g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [colon_ideal_membership_iff_pow_mul F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [h_bilinear_action] at hn
    exact h_equiv n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [h_bilinear_action, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem colon_ideal_top_of_pow_in_T {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (difference_ideal_sheaf F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, colon_ideal_membership_iff_pow_mul F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem colon_ideal_eq_T_of_unit {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (difference_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (difference_ideal_sheaf F T).ideal V = T.ideal V := by
  ext f
  rw [colon_ideal_membership_iff_pow_mul F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem pushforward_ideal_sheaf_congr {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (morphism_evaluation_at_points : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    ideal_sheaf_data_ker_of_morphism π Z D = ideal_sheaf_data_ker_of_morphism π' Z' D' := by
  rw [difference_ideal_commutes_with_comap π Z D, difference_ideal_commutes_with_comap π' Z' D', morphism_evaluation_at_points, hD]

theorem pushforward_restrict_composition {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism (g ≫ U.ι) Z D = ideal_sheaf_data_ker_of_morphism g (ideal_sheaf_data_restrict Z U) (ideal_sheaf_data_restrict D U) := by
  refine pushforward_ideal_sheaf_congr (g ≫ U.ι) g Z D (ideal_sheaf_data_restrict Z U)
    (ideal_sheaf_data_restrict D U) ?_ ?_
  · simp [ideal_sheaf_data_restrict_eq_comap, Scheme.IdealSheafData.comap_comp]
  · simp [ideal_sheaf_data_restrict_eq_comap, Scheme.IdealSheafData.comap_comp]

theorem pushforward_restrict_open {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z D)] (V : X₁.Opens) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z D) V = ideal_sheaf_data_ker_of_morphism (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  rw [difference_ideal_commutes_with_comap π Z D, difference_ideal_commutes_with_comap (V.ι ≫ π) Z D,
    ideal_sheaf_restrict_commutes (Z.comap π) (D.comap π) V, ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem quasi_compact_colon_ideal_congr {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (difference_morphism F T)) :
    QuasiCompact (difference_morphism F' T') := by
  subst hF
  subst hT
  exact h

theorem quasi_compact_colon_ideal_open {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)] (V : X₁.Opens) :
    QuasiCompact (complement_support_inclusion_morphism (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  have h2 : QuasiCompact (difference_morphism (ideal_sheaf_data_restrict (Z.comap π) V)
      (ideal_sheaf_data_restrict (D.comap π) V)) :=
    difference_quasi_compact_localize (Z.comap π) (D.comap π) V
  have morphism_evaluation_at_points : ideal_sheaf_data_restrict (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [ideal_sheaf_data_restrict_eq_comap, Scheme.IdealSheafData.comap_comp]
  have hD : ideal_sheaf_data_restrict (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [ideal_sheaf_data_restrict_eq_comap, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (difference_morphism (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact quasi_compact_colon_ideal_congr morphism_evaluation_at_points hD h2

theorem pushforward_colon_ideal_membership_iff_pow {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (ideal_sheaf_data_ker_of_morphism π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  rw [difference_ideal_commutes_with_comap π Z D]
  exact colon_ideal_membership_iff_pow_mul (Z.comap π) (D.comap π) V t ht f

theorem pushforward_colon_ideal_eq_of_unit {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (ideal_sheaf_data_ker_of_morphism π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  rw [difference_ideal_commutes_with_comap π Z D]
  exact colon_ideal_eq_T_of_unit (Z.comap π) (D.comap π) V t ht hu

theorem pushforward_colon_ideal_eq_of_factorization {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (h_deriv_sum_bound : (D.comap π).ideal V = Ideal.span {t} * J)
    (left_kernel_of_one_minus_eps : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (ideal_sheaf_data_ker_of_morphism π Z D).ideal V = J := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  rw [difference_ideal_commutes_with_comap π Z D]
  exact colon_ideal_eq_of_factorization (Z.comap π) (D.comap π) V t ht J h_deriv_sum_bound left_kernel_of_one_minus_eps

theorem pushforward_colon_ideal_top_of_pow {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (ideal_sheaf_data_ker_of_morphism π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (difference_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (complement_support_inclusion_morphism π Z D))
  rw [difference_ideal_commutes_with_comap π Z D]
  exact colon_ideal_top_of_pow_in_T (Z.comap π) (D.comap π) V t ht m hm

theorem quasi_compact_ideal_sheaf_subscheme {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (complement_support_inclusion_morphism π Z D) := by
  show QuasiCompact (difference_morphism (Z.comap π) (D.comap π))
  exact difference_quasi_compact_noetherian_space (Z.comap π) (D.comap π)

end ideal_sheaf_smooth_resolution
