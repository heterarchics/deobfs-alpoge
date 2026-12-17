import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.affine_cover_refinement
import Background.smooth_invariant_properties
import Background.smooth_base_change_finite_type
import Background.smooth_ideal_sheaf
import Background.koszul_transition_maps
import Background.flat_quasiconvex_compatibility
import Background.bracket_uniqueness
import Background.ideal_sheaf_support_5
import Background.pullback_naturality
import Background.boundary_center_validity
import Background.scheme_tower_limits
import Background.ideal_sheaf_morphism
import Background.scheme_open_cover_reduced
import Background.standard_smooth_local_cover
import Background.closed_immersion_pullback
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.filtration_morphism_data
import Background.scheme_morphism_base
import Background.smooth_locus_dense
import Background.pullback_proper_covering
import Background.vanishing_ideal_germ
import Background.smooth_local_check
import Background.scheme_iso_vanishing_ideal
import Background.smooth_locus_cover
import Background.good_resolution_criterion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_preservation_property (B : smooth_invariant_family_universe.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (complex_coeq_id : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFiniteType complex_coeq_id] [AlgebraicGeometry.QuasiCompact complex_coeq_id]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ indexed_family_pullback_along_sigma = complex_coeq_id → stratification_lift u (B k V complex_coeq_id) (B k Y indexed_family_pullback_along_sigma)

theorem smooth_preservation_holds (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence)
    (hcmp : affine_closed_immersion_compatibility.{u}) :
    smooth_preservation_property (extract_morphism_family A h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex) := by
  intro k _ _ Y V indexed_family_pullback_along_sigma complex_coeq_id _ _ _ _ _ _ _ _ u r _ hu
  exact smooth_morphism_preserves_ideal_sheaf_construction A hAlg hw h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex hcmp
    k Y V indexed_family_pullback_along_sigma complex_coeq_id u r hu

private theorem smooth_comp_right {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem smooth_comp_left {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem open_image_le_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem smooth_respects_iso (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_comp_left i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_comp_right f i r
  exact ⟨⟩

private theorem smooth_local_at_source (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := open_image_le_preimage f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) aeval_homogeneous_scaling_span_integrality_transcendence

private theorem smooth_zariski_local_at_source (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := smooth_respects_iso r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact smooth_comp_left U.ι f r
  · intro X Y f ι U hU H
    exact smooth_local_at_source r f U hU H

theorem smooth_of_covered_map {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (map_of_cover_refinement φ U V β hβ) := by
  have := smooth_zariski_local_at_source r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact smooth_comp_right _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem smooth_etale_lift {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have c_le_x : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have compact_space_of_map : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, h_affine_open_5, h_cover_5⟩ := finite_affine_open_cover_of_compact X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, h_affine_open_4, hβ, h_le_top⟩ := finite_affine_refinement_of_compact φ U h_cover_5
  have : Finite κ := hκ
  have affine_open_image : AlgebraicGeometry.IsAffine (disjoint_union_of_opens X U) := isAffine_of_affine_open_cover X U h_affine_open_5
  have h_last_hypothesis_3 : AlgebraicGeometry.IsAffine (disjoint_union_of_opens X' V) := isAffine_of_affine_open_cover X' V h_affine_open_4
  have s_comp_c_eq : CompactSpace ↥(disjoint_union_of_opens X U) := inferInstance
  have h_exists_preimage : CompactSpace ↥(disjoint_union_of_opens X' V) := inferInstance
  exact ⟨disjoint_union_of_opens X U, disjoint_union_to_scheme_morphism X U ≫ f, disjoint_union_to_scheme_morphism X U,
    disjoint_union_of_opens X' V, disjoint_union_to_scheme_morphism X' V ≫ f', disjoint_union_to_scheme_morphism X' V,
    map_of_cover_refinement φ U V β hβ,
    affine_open_image, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target (disjoint_union_to_scheme_morphism X U ≫ f), inferInstance,
    cover_morphism_surjective X U h_cover_5, rfl,
    h_last_hypothesis_3, inferInstance, inferInstance,
    quasi_compact_of_subsingleton_target (disjoint_union_to_scheme_morphism X' V ≫ f'), inferInstance,
    cover_morphism_surjective X' V h_le_top, rfl,
    smooth_of_covered_map φ r U V β hβ,
    map_of_cover_refinement_commutes_with_structure φ U V β hβ,
    (by rw [← Category.assoc, map_of_cover_refinement_commutes_with_structure, Category.assoc, hφ])⟩

theorem smooth_implies_section_property (B : smooth_invariant_family_universe.{u})
    (hB : smooth_preservation_property B) (R : stratification_class.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], smooth_invariant_etale_local B k Y p (R k Y p)) :
    resolution_axiom_B R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, affine_open_image, h_witness_53, h_obtained_6, h_shifted_cond, h_final_condition, h_v_double_prime_2, cq_ne_zero,
    h_last_hypothesis_3, h_phi, h_destructure, h_extra_hyp2, h_combined_result, term_toyvll, h_remaining, h_tuple_elem, h_compact_support_2, h_ideal_5⟩ :=
    smooth_etale_lift f f' φ r hφ
  have := affine_open_image
  have := h_witness_53
  have := h_obtained_6
  have := h_shifted_cond
  have := h_final_condition
  have := h_v_double_prime_2
  have := h_last_hypothesis_3
  have := h_phi
  have := h_destructure
  have := h_extra_hyp2
  have := h_combined_result
  have := term_toyvll
  have := h_tuple_elem
  have smooth_phi : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have smooth_morphism : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have flat_instance_5 : AlgebraicGeometry.Flat φ := inferInstance
  have h_flat_10 : AlgebraicGeometry.Flat ψ := inferInstance
  have c_flat_instance : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => h_v_double_prime_2.surj y
  have h_c_eq_zero : ∀ y : ↥X', ∃ w, c' w = y := fun y => term_toyvll.surj y
  have hA : morphism_respects_complexes c (B k W q) (R k X f) := hR k X f W q c cq_ne_zero hcs
  have hA' : morphism_respects_complexes c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' h_remaining h_c_eq_zero
  have hC : stratification_lift ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r h_ideal_5
  have h1 : morphism_respects_complexes φ ((R k X f).pullback_koszul_complex φ) (R k X f) :=
    pullback_sequence_relation (R k X f) φ
  have h2 : morphism_respects_complexes c' (((R k X f).pullback_koszul_complex φ).pullback_koszul_complex c')
      ((R k X f).pullback_koszul_complex φ) :=
    pullback_sequence_relation ((R k X f).pullback_koszul_complex φ) c'
  have h3 : morphism_respects_complexes (c' ≫ φ) (((R k X f).pullback_koszul_complex φ).pullback_koszul_complex c')
      (R k X f) := h2.comp h1
  have h4 : morphism_respects_complexes ψ ((B k W q).pullback_koszul_complex ψ) (B k W q) :=
    pullback_sequence_relation (B k W q) ψ
  have h5 : morphism_respects_complexes (c' ≫ φ) ((B k W q).pullback_koszul_complex ψ) (R k X f) := by
    have h_rank_bound : morphism_respects_complexes (ψ ≫ c) ((B k W q).pullback_koszul_complex ψ) (R k X f) := h4.comp hA
    rwa [h_compact_support_2] at h_rank_bound
  have reduction_coordinate_height_dichotomy := h3.unique_2 h5
  have h7 := reduction_coordinate_height_dichotomy.cover_refinement
  have z_sub_x_ne_zero : stratification_lift ψ ((B k W q).pullback_koszul_complex ψ).cover_refinement (B k W q) := h4.weak_morphism_implies_morphism
  have h_sub_ne_zero := hC.lift_equiv_unique z_sub_x_ne_zero
  have eval_sum_result_2 := h_sub_ne_zero.trans h7.symm
  have hd_one_one := h2.cover_refinement
  have h12 := hA'.derivation_transfer hd_one_one eval_sum_result_2
  have h13 : stratification_lift φ ((R k X f).pullback_koszul_complex φ).cover_refinement (R k X f) :=
    h1.weak_morphism_implies_morphism
  exact h13.lift_equiv_trans h12.symm

private theorem section_from_affine_resolution (B : smooth_invariant_family_universe.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      is_good_resolution k Y p (B k Y p))
    (h_jacobian_val_bounds : smooth_invariant_etale_surjective_property B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : blowup_sequence Y) (hc : smooth_invariant_etale_local B k Y p s) :
    is_good_resolution k Y p s := by
  obtain ⟨W, q, g, affine_open_image, h_witness_53, h_obtained_6, h_shifted_cond, exists_index_x, hgsurj, hgq⟩ :=
    exists_etale_affine_smooth_cover Y p
  have := affine_open_image
  have := h_witness_53
  have := h_obtained_6
  have := h_shifted_cond
  have := exists_index_x
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : morphism_respects_complexes g (B k W q) s := hc W q g hgq hsurj
  have h2 : morphism_respects_complexes g (B k W q) (B k Y p) := h_jacobian_val_bounds k Y W p q g hgq hsurj
  exact is_good_resolution.lift_equiv_trans k Y p (h2.derivation_transfer h1 (blowup_sequence.filtration_isomorphic_to_self _)) (hres k Y p)

private theorem section_property_general (B : smooth_invariant_family_universe.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      is_good_resolution k Y p (B k Y p))
    (h_jacobian_val_bounds : smooth_invariant_etale_surjective_property B) (R : stratification_class.{u})
    (scheme_morphism_prop : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], smooth_invariant_etale_local B k Y p (R k Y p))
    (h_smoothness_2 : resolution_axiom_B R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    is_good_resolution k X f (R k X f) := by
  have affine_cover_prop : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have h_nonvanishing_frame : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := affine_cover_prop i
    exact inferInstance
  have h_affine_cover : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := affine_cover_prop i
    exact inferInstance
  have h_coeff_zero_eq_2 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact quasi_compact_of_subsingleton_target (X.affineCover.f i ≫ f)
  have local_smoothness_2 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := affine_cover_prop i
    exact inferInstance
  have d : WittVectorDataStructure k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := h_affine_cover i
          haveI := h_coeff_zero_eq_2 i
          haveI := h_nonvanishing_frame i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := h_affine_cover
        top_is_zero_or_one := ?_ }
    · intro i
      have := h_affine_cover i
      have := h_coeff_zero_eq_2 i
      have := h_nonvanishing_frame i
      have := local_smoothness_2 i
      exact h_smoothness_2 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := h_affine_cover i
      have := h_coeff_zero_eq_2 i
      have := h_nonvanishing_frame i
      exact section_from_affine_resolution B hres h_jacobian_val_bounds k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (scheme_morphism_prop k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.smooth_structure_morphism, d.proper_map_of_proper_data, d.smooth_locus_inclusion_is_iso, ?_,
    d.closed_set_membership_in_data, d.singular_locus_regular_embedding⟩
  exact d.smooth_locus_dense

theorem resolution_criterion_via_hypotheses (B : smooth_invariant_family_universe.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      is_good_resolution k Y p (B k Y p))
    (h_jacobian_val_bounds : smooth_invariant_etale_surjective_property B) (hopen : smooth_invariant_open_immersion_property B)
    (subfield_membership : base_change_descent_property B) (hsmooth : smooth_preservation_property B) :
    resolution_exists.{u} := by
  have center_eq_comap_3 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact smooth_invariant_family_universe.boundary_centers_not_top B hopen k Y p i hi
  have H := resolution_from_center_condition B center_eq_comap_3 h_jacobian_val_bounds
  obtain ⟨R, scheme_morphism_prop⟩ : ∃ R : stratification_class.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        smooth_invariant_etale_local B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have h_smoothness_2 : resolution_axiom_B R :=
    smooth_implies_section_property B hsmooth R scheme_morphism_prop
  refine ⟨R, ?_, h_smoothness_2, boundary_is_valid B hopen subfield_membership R scheme_morphism_prop⟩
  refine (good_resolution_iff R).mpr ?_
  intro k _ _ X f _ _ _
  exact section_property_general B hres h_jacobian_val_bounds R scheme_morphism_prop h_smoothness_2 k X f

theorem resolution_criterion_from_data (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence) (hcmp : affine_closed_immersion_compatibility.{u})
    (normalized_ratio_eq_p : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      is_good_resolution k Y p (extract_morphism_family A h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex k Y p)) :
    resolution_exists.{u} :=
  resolution_criterion_via_hypotheses
    (extract_morphism_family A h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex) normalized_ratio_eq_p
    (extracted_family_etale_surjective_without_smoothness A hAlg hw h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex hcmp)
    (extracted_family_open_immersion_without_smoothness A hAlg hw h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex hcmp)
    (ideal_sheaf_construction_has_smooth_invariant_extension A hAlg hw h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex hcmp)
    (smooth_preservation_holds A hAlg hw h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence hex hcmp)

end ideal_sheaf_smooth_resolution

end
