import Mathlib
import Background.ideal_sheaf_lifting
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.flat_morphism_ideal_sheaf
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.tower_morphism_descent
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable {A B C : Scheme.{u}}

def open_immersion_image_open (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem open_immersion_image_open_mem_iff (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ open_immersion_image_open γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem open_immersion_image_open_range_eq (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(open_immersion_image_open γ W h).ι.base :=
  (Scheme.Opens.range_ι (open_immersion_image_open γ W h)).symm

noncomputable def open_immersion_iso_of_range_eq (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (open_immersion_image_open γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (open_immersion_image_open γ W h).ι (open_immersion_image_open_range_eq γ W h)

theorem open_immersion_iso_hom_fac (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (open_immersion_iso_of_range_eq γ W h).hom ≫ (open_immersion_image_open γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(open_immersion_image_open γ W h).ι.base := by
    intro x hx
    rw [← open_immersion_image_open_range_eq γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (open_immersion_image_open γ W h).ι (W.ι ≫ γ) hsub

theorem open_immersion_iso_inv_fac (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ = (open_immersion_image_open γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (open_immersion_image_open γ W h).ι
      (open_immersion_image_open_range_eq γ W h)).inv ≫ W.ι ≫ γ = (open_immersion_image_open γ W h).ι
  simp

theorem open_immersion_factorization_hom_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (open_immersion_iso_of_range_eq γ W h).hom ≫ (open_immersion_image_open γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, open_immersion_iso_hom_fac, Category.assoc]

theorem open_immersion_factorization_inv_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ ≫ f = (open_immersion_image_open γ W h).ι ≫ f := by
  have key : (open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ = (open_immersion_image_open γ W h).ι := by
    rw [← open_immersion_iso_hom_fac γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_final_property : (open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((open_immersion_iso_of_range_eq γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [h_final_property, key]

theorem open_immersion_implies_property (γ : A ⟶ B) [IsOpenImmersion γ] :
    blowup_boundary_convergence.pointwise_open_immersion γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem property_preserved_under_iso_ideal_sheaf_smooth_resolution_3 {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : blowup_boundary_convergence.pointwise_open_immersion γ) :
    blowup_boundary_convergence.pointwise_open_immersion (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have h_open_immersion_3 : IsOpenImmersion (U.ι ≫ γ) := hU
  have open_immersion_iso : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨open_immersion_image_open e.inv U open_immersion_iso, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (open_immersion_image_open_mem_iff e.inv U open_immersion_iso x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have v_le_bound_expr : (open_immersion_image_open e.inv U open_immersion_iso).ι ≫ e.hom ≫ γ
        = (open_immersion_iso_of_range_eq e.inv U open_immersion_iso).inv ≫ U.ι ≫ γ := by
      rw [← open_immersion_iso_inv_fac e.inv U open_immersion_iso]
      simp
    rw [v_le_bound_expr]
    have : IsOpenImmersion (open_immersion_iso_of_range_eq e.inv U open_immersion_iso).inv := inferInstance
    infer_instance

theorem surjective_open_cover_point_existence (γ : A ⟶ B)
    (hγ : blowup_boundary_convergence.pointwise_open_immersion γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ open_immersion_image_open γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (open_immersion_image_open_mem_iff γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem ideal_le_from_split_ring_map {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem affine_open_cover_spans_top {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, bilinear_form_action_on_f_i, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, bilinear_form_action_on_f_i⟩, hxf⟩

private theorem ideal_sheaf_data_comap_monotone {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem ideal_sheaf_data_ideal_le_comap {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have h_periodic_affine : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_periodic_affine⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_periodic_affine⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have left_kernel_of_one_minus_eps := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_periodic_affine⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, left_kernel_of_one_minus_eps] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine ideal_le_from_split_ring_map _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem basic_open_localization_power_membership {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem ideal_sheaf_data_le_from_open_cover {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have h_affine_open_4 : IsAffineOpen (V : B.Opens) := V.2
  have h_deformation : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine affine_open_cover_spans_top h_affine_open_4 _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, h_deriv_ne, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le h_affine_open_4 (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, h_deriv_ne⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ h_deformation a ?_
  rintro ⟨f, i, h_deriv_ne⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    ideal_sheaf_data_comap_monotone h_deriv_ne (h i)
  have h_ideal_vanishes : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    ideal_sheaf_data_ideal_le_comap (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := h_ideal_vanishes ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact basic_open_localization_power_membership V (K.ideal V) f a ha''

private theorem comap_comap_iso_hom_inv {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem ideal_sheaf_data_le_from_surjective_comap (γ : A ⟶ B)
    (hγ : blowup_boundary_convergence.pointwise_open_immersion γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine ideal_sheaf_data_le_from_open_cover
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => open_immersion_image_open γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := surjective_open_cover_point_existence γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (open_immersion_image_open γ W hW).ι ≤ K.comap (open_immersion_image_open γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (open_immersion_image_open γ W hW).ι).comap (open_immersion_iso_of_range_eq γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, open_immersion_iso_hom_fac,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (open_immersion_image_open γ W hW).ι).comap (open_immersion_iso_of_range_eq γ W hW).hom
        ≤ (K.comap (open_immersion_image_open γ W hW).ι).comap (open_immersion_iso_of_range_eq γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (open_immersion_image_open γ W hW).ι).comap (open_immersion_iso_of_range_eq γ W hW).hom).comap
          (open_immersion_iso_of_range_eq γ W hW).inv
        ≤ ((K.comap (open_immersion_image_open γ W hW).ι).comap (open_immersion_iso_of_range_eq γ W hW).hom).comap
          (open_immersion_iso_of_range_eq γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (open_immersion_iso_of_range_eq γ W hW).inv h1
    rwa [comap_comap_iso_hom_inv, comap_comap_iso_hom_inv] at h2

private theorem smooth_precompose_open_immersion {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem smooth_postcompose_iso {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem smooth_descend_surjective_ideal_sheaf_smooth_resolution {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : blowup_boundary_convergence.pointwise_open_immersion γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => surjective_open_cover_point_existence γ hγ b
  have htop : (⨆ b : ↥B, open_immersion_image_open γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ b : ↥B, AlgebraicGeometry.Smooth ((open_immersion_image_open γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine smooth_postcompose_iso (open_immersion_iso_of_range_eq γ (U b) (hU b))
      ((open_immersion_image_open γ (U b) (hU b)).ι ≫ f) ?_
    rw [open_immersion_factorization_hom_comp γ (U b) (hU b) f]
    exact smooth_precompose_open_immersion (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop eval_homogeneous_scaling_integral_nullstellensatz

private theorem pullback_snd_is_smooth {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : blowup_boundary_convergence.pointwise_open_immersion g) (t : W ⟶ Y) :
    blowup_boundary_convergence.pointwise_open_immersion (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem smooth_descends_surjective {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : blowup_boundary_convergence.pointwise_open_immersion γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine smooth_postcompose_iso (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact smooth_descend_surjective_ideal_sheaf_smooth_resolution (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (pullback_snd_is_smooth γ hγ Z.subschemeι) h2

private theorem open_immersion_compatibility {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : tale_chart_data (γ ≫ q) V m) :
    ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affine_space_structure_morphism k m
      = (open_immersion_image_open γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ affine_space_structure_morphism k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ affine_space_structure_morphism k m
        = X.homOfLE hWV ≫ c.map ≫ affine_space_structure_morphism k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.tale_chart_commute]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affine_space_structure_morphism k m
      = (open_immersion_iso_of_range_eq γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ affine_space_structure_morphism k m := by
        simp only [Category.assoc]
    _ = (open_immersion_iso_of_range_eq γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (open_immersion_image_open γ W hW).ι ≫ q := open_immersion_factorization_inv_comp γ W hW q

private theorem open_immersion_map_etale {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : tale_chart_data (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale_map
  have : IsOpenImmersion (open_immersion_iso_of_range_eq γ W hW).inv := inferInstance
  infer_instance

private noncomputable def pullback_section_construction {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : tale_chart_data (γ ≫ q) V m) :
    tale_chart_data q (open_immersion_image_open γ W hW) m where
  map := (open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  tale_chart_commute := open_immersion_compatibility q γ hWV hW c
  etale_map := open_immersion_map_etale q γ hWV hW c

private theorem pullback_section_comap_decomposition {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : tale_chart_data (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (pullback_section_construction q γ hWV hW c).pullback_ideal T
      = ((c.pullback_ideal T).comap (X.homOfLE hWV)).comap (open_immersion_iso_of_range_eq γ W hW).inv := by
  have e1 : ((c.pullback_ideal T).comap (X.homOfLE hWV)).comap (open_immersion_iso_of_range_eq γ W hW).inv
      = (c.pullback_ideal T).comap ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.pullback_ideal T).comap ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV)
      = (coordinate_ideal_sheaf_data k m T).comap
          (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [tale_chart_data.pullback_ideal_eq, ← Scheme.IdealSheafData.comap_comp]
  have phi_preserves_sum_condition : (coordinate_ideal_sheaf_data k m T).comap
        (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (pullback_section_construction q γ hWV hW c).pullback_ideal T :=
    congrArg (fun g => (coordinate_ideal_sheaf_data k m T).comap g)
      (Category.assoc (open_immersion_iso_of_range_eq γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans phi_preserves_sum_condition).symm

private theorem ideal_sheaf_data_comap_open_immersion {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    ideal_sheaf_data_restrict J (open_immersion_image_open γ W hW)
      = ((ideal_sheaf_data_restrict (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (open_immersion_iso_of_range_eq γ W hW).inv := by
  have hcomp : (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (open_immersion_image_open γ W hW).ι := by
    calc (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (open_immersion_iso_of_range_eq γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (open_immersion_iso_of_range_eq γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (open_immersion_image_open γ W hW).ι := open_immersion_iso_inv_fac γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (open_immersion_iso_of_range_eq γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have phi_preserves_sum_condition : (J.comap γ).comap (((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have bounded_rational_projection_from_linear_map : J.comap ((((open_immersion_iso_of_range_eq γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (open_immersion_image_open γ W hW).ι := by rw [hcomp]
  show J.comap (open_immersion_image_open γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (open_immersion_iso_of_range_eq γ W hW).inv
  exact ((e1.trans e2).trans (phi_preserves_sum_condition.trans bounded_rational_projection_from_linear_map)).symm

theorem resolution_descends_surjective {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : blowup_boundary_convergence.pointwise_open_immersion γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : locally_generated_by_chart (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    locally_generated_by_chart p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have h_mem_zero_locus_2 : a ∈ (Z.comap γ).support := by
    rw [← multiplicity_pos_iff_support]
    refine le_trans ?_ (comap_ideal_sheaf_stalk_le γ Z a)
    rw [ha]
    exact (multiplicity_pos_iff_support Z x).mpr hx
  obtain ⟨V, vars_subset_v, m, c, rat_seq_from_element, S, hinj, hnone, hsome, h_proper_analytic⟩ := h a h_mem_zero_locus_2
  obtain ⟨upper_sub, upper_bound_2, h_bound_54⟩ := hγ a
  have h_open_immersion_6 : IsOpenImmersion (upper_sub.ι ≫ γ) := h_bound_54
  have hWV : V ⊓ upper_sub ≤ V := inf_le_left
  have hWU : V ⊓ upper_sub ≤ upper_sub := inf_le_right
  have a_not_mem_w : a ∈ V ⊓ upper_sub := ⟨vars_subset_v, upper_bound_2⟩
  have submodule_comp : (V ⊓ upper_sub).ι ≫ γ = A.homOfLE hWU ≫ upper_sub.ι ≫ γ := by
    calc (V ⊓ upper_sub).ι ≫ γ = (A.homOfLE hWU ≫ upper_sub.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ upper_sub.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ upper_sub).ι ≫ γ) := by
    rw [submodule_comp]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ upper_sub).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact a_not_mem_w
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ open_immersion_image_open γ (V ⊓ upper_sub) hW := by
    refine (open_immersion_image_open_mem_iff γ (V ⊓ upper_sub) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ upper_sub).ι ≫ γ).base w = γ.base ((V ⊓ upper_sub).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨open_immersion_image_open γ (V ⊓ upper_sub) hW, hxP, m, pullback_section_construction p γ hWV hW c, rat_seq_from_element, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti main_theorem_conjugation_vanishing
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [ideal_sheaf_data_comap_open_immersion γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [ideal_sheaf_data_comap_open_immersion γ hWV hW (L[i]'hi), h1, pullback_section_comap_decomposition]
  · rw [ideal_sheaf_data_comap_open_immersion γ hWV hW Z, h_proper_analytic, pullback_section_comap_decomposition]

private theorem smooth_3 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.proj_succ j, Category.assoc]
      rw [he]
      exact smooth_preserved_under_composition_with_condition (t.boundary_chart_satisfies_condition j hj) (t.blowup_map j hj)

private theorem resolution_compatibility_with_morphism {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : scheme_tower X}
    (t : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.pullback_map_x D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [scheme_tower.proj_zero_2, t.proj_zero]
      exact t.pullback_map_zero_compat D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.pullback_map_x D (j + 1) hi ≫ d.map j = t.map j ≫ t.pullback_map_x D j (le_of_lt hj) :=
        t.pullback_map_commute D j hj
      have h2 : t.pullback_map_x D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.pullback_map_x D (j + 1) hi ≫ d.proj (j + 1)
          = t.pullback_map_x D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [scheme_tower.proj_succ]
        _ = (t.pullback_map_x D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.pullback_map_x D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.pullback_map_x D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.proj_succ j]

private theorem ideal_bound_from_resolution {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : scheme_tower X}
    (t : deformation_data_ideal_sheaf_smooth_resolution (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      blowup_boundary_convergence.pointwise_open_immersion (D.comp i (t.length_le_underlying hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (t.pullback_map_x D i (le_of_lt hi))) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := smooth_3 t i (le_of_lt hi)
  have homogeneous_poly_norm_bound_variety_ideal_tools : t.ideal i ≤ t.center i ^ m :=
    smooth_ideal_power_from_list (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.boundary_chart_satisfies_condition i hi) m (t.h_tower_cond i hi)
  have : AlgebraicGeometry.Surjective (t.pullback_map_x D i (le_of_lt hi)) :=
    t.pullback_map_surjective D i (le_of_lt hi)
  have hc : (d.center i).comap (t.pullback_map_x D i (le_of_lt hi)) = t.center i :=
    (t.center_eq_comap D i hi).symm
  refine ideal_sheaf_data_le_from_surjective_comap (t.pullback_map_x D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (t.pullback_map_x D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := homogeneous_poly_norm_bound_variety_ideal_tools
    _ = ((d.center i).comap (t.pullback_map_x D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.pullback_map_x D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_pow (d.center i) (t.pullback_map_x D i (le_of_lt hi)) m).symm

private theorem ideal_comap_from_resolution {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : scheme_tower X}
    (t : deformation_data_ideal_sheaf_smooth_resolution (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      blowup_boundary_convergence.pointwise_open_immersion (D.comp i (t.length_le_underlying hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (t.pullback_map_x D i hi) := by
  have hlen : t.length = d.length := t.length_eq_of_descent D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.pullback_map_x D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.pullback_map_zero_compat D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.derivation_closed_ideal_is_zero
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.pullback_map_x D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.pullback_map_x D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m 0).comap (t.pullback_map_x D 0 hi) := by rw [scheme_tower.iterated_ideal_base_case]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_m_le_j : t.ideal j = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (t.pullback_map_x D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j ≤ d.center j ^ m :=
        ideal_bound_from_resolution t D hcomp j hj h_m_le_j
      have h_j_def : j < d.length := by rw [← hlen]; exact hj
      have index_le_length_2 : j + 1 ≤ d.length := h_j_def
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_det_nonzero (j + 1) index_le_length_2
      obtain ⟨B, hB, -⟩ := comap_factorization_exists_unique_flat (d.map j) (d.center j)
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j) m (d.blowup_map j h_j_def) hle
      have ideal_sheaf_inclusion : ideal_sheaf_data_comap (d.map j) (d.center j) ^ m * d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)
          = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (d.map j) := d.iterated_ideal_divisibility I m j ⟨B, hB⟩
      have homogeneous_component_mul_of_homogeneous : t.pullback_map_x D (j + 1) hi ≫ d.map j = t.map j ≫ t.pullback_map_x D j (le_of_lt hj) :=
        t.pullback_map_commute D j hj
      have h_extra_49 : ideal_sheaf_data_comap (t.map j) (t.center j)
          = (ideal_sheaf_data_comap (d.map j) (d.center j)).comap (t.pullback_map_x D (j + 1) hi) :=
        t.tower_map_center_comap_compatibility D j hj
      have key : ideal_sheaf_data_comap (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = ideal_sheaf_data_comap (t.map j) (t.center j) ^ m *
              (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) := by
        calc ideal_sheaf_data_comap (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.tower_index_bound j hj
          _ = ((d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (t.pullback_map_x D j (le_of_lt hj))).comap (t.map j) := by
              rw [h_m_le_j]
          _ = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (t.map j ≫ t.pullback_map_x D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (t.pullback_map_x D (j + 1) hi ≫ d.map j) := by rw [homogeneous_component_mul_of_homogeneous]
          _ = ((d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (d.map j)).comap (t.pullback_map_x D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (ideal_sheaf_data_comap (d.map j) (d.center j) ^ m *
                d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) := by rw [ideal_sheaf_inclusion]
          _ = (ideal_sheaf_data_comap (d.map j) (d.center j) ^ m).comap (t.pullback_map_x D (j + 1) hi) *
                (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) :=
              Scheme.IdealSheafData.comap_mul _ _ _
          _ = ((ideal_sheaf_data_comap (d.map j) (d.center j)).comap (t.pullback_map_x D (j + 1) hi)) ^ m *
                (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_pow]
          _ = ideal_sheaf_data_comap (t.map j) (t.center j) ^ m *
                (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (j + 1)).comap (t.pullback_map_x D (j + 1) hi) := by rw [h_extra_49]
      exact ideal_sheaf_pow_mul_cancel
        (invertible_pullback (t.blowup_map j hj)) m key

private theorem resolution_lifts_to_divisor {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : scheme_tower X)
    (t : deformation_data_ideal_sheaf_smooth_resolution (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      blowup_boundary_convergence.pointwise_open_immersion (D.comp i (t.length_le_underlying hi))) :
    d.tower_conditions p I m E := by
  have hlen : t.length = d.length := t.length_eq_of_descent D
  have h_indexed_bound_4 : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i).comap (t.pullback_map_x D i hi) :=
    ideal_comap_from_resolution t D h_det_nonzero hcomp
  have hle : ∀ i : ℕ, i < t.length → d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i ≤ d.center i ^ m := by
    intro i hi
    exact ideal_bound_from_resolution t D hcomp i hi (h_indexed_bound_4 i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i fiber_product_construction
    have hi : i < t.length := by rw [hlen]; exact fiber_product_construction
    have index_le_length : i + 1 ≤ d.length := fiber_product_construction
    have : IsLocallyNoetherian (d.obj (i + 1)) := h_det_nonzero (i + 1) index_le_length
    obtain ⟨B, hB, -⟩ := comap_factorization_exists_unique_flat (d.map i) (d.center i)
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m (d.blowup_map i fiber_product_construction) (hle i hi)
    exact ⟨B, hB⟩
  · intro i fiber_product_construction
    have hi : i < t.length := by rw [hlen]; exact fiber_product_construction
    exact support_subset_vanishing_locus (d.center i) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m (hle i hi)
  · intro i fiber_product_construction
    have hi : i < t.length := by rw [hlen]; exact fiber_product_construction
    have : AlgebraicGeometry.Surjective (t.pullback_map_x D i (le_of_lt hi)) :=
      t.pullback_map_surjective D i (le_of_lt hi)
    refine smooth_descends_surjective (t.pullback_map_x D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.pullback_map_x D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap D i hi).symm
    have hpr : t.pullback_map_x D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, resolution_compatibility_with_morphism t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.boundary_chart_smooth_morphism i hi
  · intro i fiber_product_construction
    have hi : i < t.length := by rw [hlen]; exact fiber_product_construction
    have : AlgebraicGeometry.Surjective (t.pullback_map_x D i (le_of_lt hi)) :=
      t.pullback_map_surjective D i (le_of_lt hi)
    refine resolution_descends_surjective (d.proj i ≫ p) (t.pullback_map_x D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.iterated_boundary_list E i) ?_
    have hc : (d.center i).comap (t.pullback_map_x D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap D i hi).symm
    have hb : (d.iterated_boundary_list E i).map (fun A => A.comap (t.pullback_map_x D i (le_of_lt hi))) = t.boundary i :=
      (t.boundary_eq_map_comap D h_det_nonzero aeval_cone_gen_resultant i (le_of_lt hi)).symm
    have hpr : t.pullback_map_x D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, resolution_compatibility_with_morphism t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.boundary_chart_satisfies_condition i hi

theorem main_divisor_property (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (uniform_family : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T : torsion_data.{u})
    (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    [AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)]
    [AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (h_open_immersion_5 : blowup_boundary_convergence.pointwise_open_immersion (atlas_tower_lift_construction.atlas_transition_morphism T h.valid))
    (h_mult_ge_one : 1 ≤ atlas_tower_lift_construction.multiplicity_index T)
    (d : scheme_tower T.scheme)
    (hpb : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).toscheme_tower.to_sphereLike d.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).length,
      IsLocallyNoetherian ((blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).obj i))
    (hcomp : ∀ D : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
        (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike,
      ∀ (i : ℕ) (hi : i ≤ (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).length),
        blowup_boundary_convergence.pointwise_open_immersion
          (D.comp i ((blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).length_le_underlying hi))) :
    d.tower_conditions T.stratum_inclusion (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
      (atlas_tower_lift_construction.multiplicity_index T) T.boundary := by
  have : AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism T h.valid) := inferInstance
  have D : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike :=
    hpb.of_exists_comp
  exact resolution_lifts_to_divisor T.stratum_inclusion (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
    (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid) (atlas_tower_lift_construction.multiplicity_index T) T.boundary d
    (blowup_boundary_convergence.construct_resolution_data hinv uniform_family T h.valid) D h_det_nonzero aeval_cone_gen_resultant (hcomp D)

end ideal_sheaf_smooth_resolution
