import Mathlib
import Background.scheme_ideal_coprod
import Background.ideal_sheaf_lifting
import Background.difference_ideal_sheaf
import Background.pushforward_ideal_filtration
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.scheme_presheaf_morphism
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_localization_4
import Background.closed_open_subscheme_complement
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_smooth_tower

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem bijective_ring_hom_preserves_ideal_intersection {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) (I J : Ideal R) :
    Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).1
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).2
  · intro y hy
    obtain ⟨x, rfl⟩ := hφ.2 y
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).1
    obtain ⟨b, hb, hbx⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).2
    have kernel_nonzero_hyp : a = x := hφ.1 hax
    have h_dist_bound_5 : b = x := hφ.1 hbx
    refine Ideal.mem_map_of_mem φ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rwa [kernel_nonzero_hyp] at ha
    · rwa [h_dist_bound_5] at hb

private theorem open_immersion_app_le_bijective_ideal_sheaf_smooth_resolution {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (S : A.Opens) (e : S ≤ f ⁻¹ᵁ (f ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE f (f ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE f (f ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' f S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem ideal_sheaf_data_inf_commutes_with_eval {Y : Scheme.{u}} (A B : Y.IdealSheafData) (U : Y.Opens) :
    ideal_sheaf_data_restrict (A ⊓ B) U = ideal_sheaf_data_restrict A U ⊓ ideal_sheaf_data_restrict B U := by
  simp only [ideal_sheaf_data_restrict_eq_comap]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have h_affine_open_5 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) = V.1 := U.ι.preimage_image_eq V.1
  have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := hpre.ge
  have hbij := open_immersion_app_le_bijective_ideal_sheaf_smooth_resolution U.ι V.1 e
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (A ⊓ B) U.ι ⟨_, h_affine_open_5⟩ V e,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict A U.ι ⟨_, h_affine_open_5⟩ V e,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict B U.ι ⟨_, h_affine_open_5⟩ V e]
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  exact bijective_ring_hom_preserves_ideal_intersection _ hbij _ _

theorem ideal_sheaf_data_comap_eta {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (support_in_u : IsClosed (U : Set Y))
    (morphism_evaluation_at_points : (Z.support : Set Y) ⊆ (U : Set Y)) :
    pushforward_ideal U.ι (Z.comap U.ι) = Z := by
  have hmem : ∀ x : ↥Z.subscheme, x ∈ (Z.subschemeι ⁻¹ᵁ U) := by
    intro x
    have hx : Z.subschemeι.base x ∈ (Z.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    exact morphism_evaluation_at_points hx
  have key : ∀ y : ↥Z.subscheme,
      y ∈ Set.range ⇑(Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)).base := by
    intro y
    rw [Scheme.Opens.range_ι]
    exact hmem y
  obtain ⟨e, he⟩ : ∃ e : Z.subscheme ⟶ (Z.subschemeι ⁻¹ᵁ U).toScheme,
      e ≫ Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) = 𝟙 Z.subscheme := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) (𝟙 Z.subscheme)
      (fun y _ => key y), ?_⟩
    exact IsOpenImmersion.lift_fac ..
  have h2 : Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ e = 𝟙 (Z.subschemeι ⁻¹ᵁ U).toScheme := by
    rw [← cancel_mono (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)), Category.assoc, he,
      Category.comp_id, Category.id_comp]
  have : IsIso (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) := ⟨⟨e, h2, he⟩⟩
  rw [ideal_sheaf_data_comap_eq_kernel, ← kernel_preimage_compose_eq Z U,
    ker_eq_of_iso_factor (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ Z.subschemeι) Z.subschemeι
      (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) rfl,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem scheme_hom_composition_base {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base := by
  funext x
  simp

private theorem closed_immersion_composed_with_closed_open_is_closed_embedding {S Y : Scheme.{u}} (f : S ⟶ Y)
    [IsClosedImmersion f] (U : S.Opens) (hU : IsClosed (U : Set S)) :
    Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base := by
  have is_closed_embedding_2 : Topology.IsClosedEmbedding ⇑U.ι.base := by
    refine ⟨U.ι.isOpenEmbedding.toIsEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU
  rw [scheme_hom_composition_base]
  exact (Scheme.Hom.isClosedEmbedding f).comp is_closed_embedding_2

theorem ker_support_of_closed_open_composition {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by
  have hce : Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base :=
    closed_immersion_composed_with_closed_open_is_closed_embedding f U hU
  have : QuasiCompact (U.ι ≫ f) := by
    constructor
    intro V _ hV
    exact hce.isCompact_preimage hV
  have hrange : Set.range ⇑(U.ι ≫ f).base = ⇑f.base '' (U : Set S) := by
    rw [scheme_hom_composition_base, Set.range_comp, Scheme.Opens.range_ι]
  have hclosed : IsClosed (⇑f.base '' (U : Set S)) := by
    rw [← hrange]
    exact hce.isClosed_range
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (Set.range ⇑(U.ι ≫ f).base) = ⇑f.base '' (U : Set S) := by
    rw [hrange]
    exact hclosed.closure_eq
  rw [Scheme.Hom.support_ker]
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

private theorem scheme_comp_base_range {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Set.range ⇑(a ≫ b).base = ⇑b.base '' Set.range ⇑a.base := by
  rw [scheme_hom_composition_base, Set.range_comp]

private theorem closed_embedding_implies_quasi_compact {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : Topology.IsClosedEmbedding ⇑g.base) : QuasiCompact g := by
  constructor
  intro V _ hV
  exact hg.isCompact_preimage hV

private theorem range_independence_under_open_factorization {S Y : Scheme.{u}} (f : S ⟶ Y) (U : S.Opens)
    (W : Y.Opens) (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base
      = Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base := by
  have h2 : (((U.ι ≫ f) ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme)
      = ⇑U.ι.base ⁻¹' ((f ⁻¹ᵁ W : S.Opens) : Set S) := rfl
  rw [scheme_comp_base_range, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h2,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine Set.inter_eq_left.mpr ?_
  intro x hx
  exact hW hx

theorem ideal_sheaf_data_ker_invariance_under_closed_open {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) (W : Y.Opens)
    (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    ideal_sheaf_data_restrict (Scheme.Hom.ker (U.ι ≫ f)) W = ideal_sheaf_data_restrict (Scheme.Hom.ker f) W := by
  have h_closed_embedding : Topology.IsClosedEmbedding ⇑f.base := Scheme.Hom.isClosedEmbedding f
  have closed_immersion_5 : IsClosedImmersion U.ι :=
    AlgebraicGeometry.Scheme.Opens.closed_open_is_closed_immersion U hU
  have h_quasi_compact_7 : QuasiCompact f := closed_embedding_implies_quasi_compact f h_closed_embedding
  have h_quasi_compact_11 : QuasiCompact (U.ι ≫ f) := by
    refine closed_embedding_implies_quasi_compact _ ?_
    rw [scheme_hom_composition_base]
    exact h_closed_embedding.comp (Scheme.Hom.isClosedEmbedding U.ι)
  have hrange : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base
      = Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base :=
    (range_independence_under_open_factorization f U W hW).symm
  have hfac : ∀ e : (f ⁻¹ᵁ W).toScheme ⟶ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme,
      e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) →
      e ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W := by
    intro e he
    have coroot_commutes_with_other_e : (e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W)) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) := by
      rw [Category.assoc]
      exact he
    rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, coroot_commutes_with_other_e]
  have key : (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W :=
    hfac _ (IsOpenImmersion.isoOfRangeEq_hom_fac ..)
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, hom_ker_comap_eq_restriction_ker (U.ι ≫ f) W,
    hom_ker_comap_eq_restriction_ker f W]
  exact (ker_eq_of_iso_factor (f ∣_ W) ((U.ι ≫ f) ∣_ W)
    (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom key).symm

theorem pullback_ideal_sheaf_data_evaluation_congruence {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : ideal_sheaf_data_restrict A W = ideal_sheaf_data_restrict B W) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z A) (f ⁻¹ᵁ W)
      = ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z A) (f ⁻¹ᵁ W)
      = ideal_sheaf_data_ker_of_morphism (f ∣_ W) (ideal_sheaf_data_restrict Z W) (ideal_sheaf_data_restrict A W) := by
    rw [pushforward_restrict_open f Z A (f ⁻¹ᵁ W), hcomp,
      pushforward_restrict_composition W (f ∣_ W) Z A]
  have hB : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z B) (f ⁻¹ᵁ W)
      = ideal_sheaf_data_ker_of_morphism (f ∣_ W) (ideal_sheaf_data_restrict Z W) (ideal_sheaf_data_restrict B W) := by
    rw [pushforward_restrict_open f Z B (f ⁻¹ᵁ W), hcomp,
      pushforward_restrict_composition W (f ∣_ W) Z B]
  rw [hA, hB, h]

private theorem closed_immersion_square_ker_local {S Y S₁ Y₁ : Scheme.{u}}
    [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁))
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker ι₁ = ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker ι))
    (W₁ W₂ : Y.Opens) (hcov : ∀ y : Y, y ∈ W₁ ∨ y ∈ W₂)
    (h₁ : (ι ⁻¹ᵁ W₁ : S.Opens) ≤ U)
    (h₂ : ∀ x : S, x ∈ U → ι.base x ∉ W₂) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hbase : ∀ x : S₁, f.base (ι₁.base x) = ι.base (g.base x) := by
    intro x
    have norm_le_one_2 : (ι₁ ≫ f).base x = f.base (ι₁.base x) := by simp
    have h_infimum : (g ≫ ι).base x = ι.base (g.base x) := by simp
    rw [← norm_le_one_2, ← h_infimum, hsq]
  have h_open_subset_2 : (ι₁ ⁻¹ᵁ (f ⁻¹ᵁ W₁) : S₁.Opens) ≤ (g ⁻¹ᵁ U : S₁.Opens) := by
    intro x hx
    have hx' : f.base (ι₁.base x) ∈ W₁ := hx
    rw [hbase x] at hx'
    have hmem : g.base x ∈ (ι ⁻¹ᵁ W₁ : S.Opens) := hx'
    exact h₁ hmem
  refine ideal_sheaf_data_eq_of_cover_ideal_sheaf_smooth_resolution _ _
    (fun b : Bool => cond b (f ⁻¹ᵁ W₁) (f ⁻¹ᵁ W₂)) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    refine TopologicalSpace.Opens.mem_iSup.mpr ?_
    rcases hcov (f.base y) with hy | hy
    · exact ⟨true, hy⟩
    · exact ⟨false, hy⟩
  · intro b
    cases b with
    | false =>
      show ideal_sheaf_data_restrict (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂)
        = ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₂)
      have t1 : ideal_sheaf_data_restrict (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂) = ⊤ := by
        refine (ideal_sheaf_localization_eq_top_iff _ _).mpr ?_
        intro y hy hmem
        have tau_maps_into_o : y ∈ ((Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)).support : Set ↥Y₁) := hmem
        rw [ker_support_of_closed_open_composition ι₁ (g ⁻¹ᵁ U) hU₁] at tau_maps_into_o
        obtain ⟨x, hxU, rfl⟩ := tau_maps_into_o
        have h_x_in_u : g.base x ∈ U := hxU
        have hfy : f.base (ι₁.base x) ∈ W₂ := hy
        rw [hbase x] at hfy
        exact h₂ (g.base x) h_x_in_u hfy
      have t2 : ideal_sheaf_data_restrict (Scheme.Hom.ker (U.ι ≫ ι)) W₂ = ⊤ := by
        refine (ideal_sheaf_localization_eq_top_iff _ _).mpr ?_
        intro y hy hmem
        have tau_maps_into_o : y ∈ ((Scheme.Hom.ker (U.ι ≫ ι)).support : Set ↥Y) := hmem
        rw [ker_support_of_closed_open_composition ι U hU] at tau_maps_into_o
        obtain ⟨x, hxU, rfl⟩ := tau_maps_into_o
        have h_x_in_u : x ∈ U := hxU
        exact h₂ x h_x_in_u hy
      have bound_on_bind_one_pow_lie_lattice_entry_bounds : ideal_sheaf_data_restrict (Scheme.Hom.ker (U.ι ≫ ι)) W₂
          = ideal_sheaf_data_restrict (⊤ : Y.IdealSheafData) W₂ := by
        rw [t2]
        exact (Scheme.IdealSheafData.comap_top ..).symm
      have htop : ideal_sheaf_data_ker_of_morphism f Z (⊤ : Y.IdealSheafData) = (⊤ : Y₁.IdealSheafData) := by
        refine le_antisymm le_top ?_
        have hle := comap_le_transform f Z (⊤ : Y.IdealSheafData)
        rwa [Scheme.IdealSheafData.comap_top] at hle
      rw [t1, pullback_ideal_sheaf_data_evaluation_congruence f Z W₂ _ _ bound_on_bind_one_pow_lie_lattice_entry_bounds, htop]
      exact (Scheme.IdealSheafData.comap_top ..).symm
    | true =>
      show ideal_sheaf_data_restrict (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₁)
        = ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₁)
      have e1 := ideal_sheaf_data_ker_invariance_under_closed_open ι₁ (g ⁻¹ᵁ U) hU₁ (f ⁻¹ᵁ W₁) h_open_subset_2
      have e2 := ideal_sheaf_data_ker_invariance_under_closed_open ι U hU W₁ h₁
      rw [e1, existence_of_differentiable_determinant_function, pullback_ideal_sheaf_data_evaluation_congruence f Z W₁ _ _ e2]

theorem closed_immersion_square_ker_global {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker ι₁ = ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = ideal_sheaf_data_ker_of_morphism f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have is_closed_embedding : Topology.IsClosedEmbedding ⇑ι.base := Scheme.Hom.isClosedEmbedding ι
  have hinj : Function.Injective ⇑ι.base := is_closed_embedding.toIsEmbedding.injective
  have h_closed_compl : IsClosed ((U : Set S)ᶜ) := isClosed_compl_iff.mpr U.isOpen
  have h_image_closed_2 : IsClosed (⇑ι.base '' (U : Set S)) := is_closed_embedding.isClosedMap _ hU
  have h_is_closed_11 : IsClosed (⇑ι.base '' ((U : Set S)ᶜ)) := is_closed_embedding.isClosedMap _ h_closed_compl
  have hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁) :=
    isOpen_compl_iff.mp (g ⁻¹ᵁ (⟨(U : Set S)ᶜ, hU.isOpen_compl⟩ : S.Opens)).isOpen
  refine closed_immersion_square_ker_local ι ι₁ g f hsq Z U hU hU₁ existence_of_differentiable_determinant_function
    ⟨(⇑ι.base '' ((U : Set S)ᶜ))ᶜ, h_is_closed_11.isOpen_compl⟩
    ⟨(⇑ι.base '' (U : Set S))ᶜ, h_image_closed_2.isOpen_compl⟩ ?_ ?_ ?_
  · intro y
    by_cases hy : y ∈ ⇑ι.base '' (U : Set S)
    · left
      obtain ⟨x, hxU, rfl⟩ := hy
      show ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ
      rintro ⟨x', h_x_prime_mem, hx'⟩
      have hx'U : x' ∈ (U : Set S) := by
        rw [hinj hx']
        exact hxU
      exact absurd hx'U h_x_prime_mem
    · right
      show y ∈ (⇑ι.base '' (U : Set S))ᶜ
      exact hy
  · intro x hx
    have hx' : ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ := hx
    by_contra hxU
    exact absurd (show ι.base x ∈ ⇑ι.base '' ((U : Set S)ᶜ) from ⟨x, hxU, rfl⟩) hx'
  · intro x hxU hmem
    have tau_maps_into_o : ι.base x ∈ (⇑ι.base '' (U : Set S))ᶜ := hmem
    exact absurd (show ι.base x ∈ ⇑ι.base '' (U : Set S) from ⟨x, hxU, rfl⟩) tau_maps_into_o

theorem comap_domain_singleton {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (Z : Y.IdealSheafData) (W : Y.Opens) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_comap f Z) (f ⁻¹ᵁ W)
      = ideal_sheaf_data_comap (f ∣_ W) (ideal_sheaf_data_restrict Z W) := by
  show (Z.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W))
      = (Z.comap (Scheme.Opens.ι W)).comap (f ∣_ W)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι]

theorem ideal_sheaf_data_restrict_commute {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z D : Y.IdealSheafData) (W : Y.Opens) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism f Z D) (f ⁻¹ᵁ W)
      = ideal_sheaf_data_ker_of_morphism (f ∣_ W) (ideal_sheaf_data_restrict Z W) (ideal_sheaf_data_restrict D W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  rw [pushforward_restrict_open f Z D (f ⁻¹ᵁ W), hcomp,
    pushforward_restrict_composition W (f ∣_ W) Z D]

end ideal_sheaf_smooth_resolution
