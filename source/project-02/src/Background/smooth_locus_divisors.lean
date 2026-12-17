import Mathlib
import Background.blowup_factorization
import Background.filtration_nontrivial_index
import Background.ideal_sheaf_restriction_2
import Background.smooth_resolution_pullback
import Background.smooth_base_change_finite_type
import Background.smooth_resolution_exists
import Background.flat_generalizing_map
import Background.ideal_sheaf_support_5
import Background.scheme_tower_limits
import Background.smooth_morphism_factorization
import Background.smooth_stratification
import Background.smooth_transfer_morphism
import Background.nash_blowing_up_generic
import Background.stratification_admissibility
import Background.smooth_ideal_transfer
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.smooth_base_change
import Background.closed_immersion_kernel
import Background.borel_dimension_induction
import Background.resolution_inductive_hypotheses_2
import Background.resolution_sheaf_data
import Background.boundary_pair_structure
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_list_equiv
import Background.divisor_cover_construction
import Background.torsion_data_construction
import Background.ideal_sheaf_construction
import Background.kernel_radical_support
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.center_subscheme_telescope
import Background.affine_scheme_morphism
import Background.irreducible_closed_embedding
import Background.affine_space_smoothness
import Background.noetherian_scheme_filtration
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.transition_morphism_tower
import Background.affine_embedding_tower
import Background.canonical_field_extension
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem open_immersion_smooth_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem smooth_locus_composition {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem singular_locus_complement {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(singular_locus_closed f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem closed_immersion_ker_restrict {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  open_immersion_smooth_transfer.kernel_comap_pullback_open_immersion_smooth_transfer f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem affine_chart_smoothness_compat {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (h : S.tower_center_condition) : S.to_scheme_morphism h = (S.mk_tower_structure h).cover_refinement := rfl

private noncomputable def restrict_divisor_cover {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (h_smooth_27 : smooth_implies_smooth_resolution_exists.{u}) (r : Γ(D.ambient_affine_space, ⊤)) :
    smooth_closed_immersion_data k (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι ≫ indexed_family_pullback_along_sigma) where
  ambient_affine_space := (D.ambient_affine_space.basicOpen r).toScheme
  ambient_structure_morphism := (D.ambient_affine_space.basicOpen r).ι ≫ D.ambient_structure_morphism
  emb := D.emb ∣_ D.ambient_affine_space.basicOpen r
  ambient_affine := (AlgebraicGeometry.isAffineOpen_top D.ambient_affine_space).basicOpen r
  ambient_smooth := by
    have := D.ambient_smooth
    have := open_immersion_smooth_ideal_sheaf_smooth_resolution (D.ambient_affine_space.basicOpen r)
    infer_instance
  ambient_locally_finite_type := inferInstance
  h_quasi_compact_19 := by
    have : AlgebraicGeometry.IsAffine (D.ambient_affine_space.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.ambient_affine_space).basicOpen r
    exact inferInstance
  is_closed_immersion_2 := inferInstance
  gen_preservation := by
    rw [closed_immersion_ker_restrict]
    exact D.gen_preservation.open_immersion_preserves_gen_generic _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  tale_covering_cond := by
    have := D.ambient_smooth
    have := open_immersion_smooth_ideal_sheaf_smooth_resolution (D.ambient_affine_space.basicOpen r)
    exact h_smooth_27 k _ _ inferInstance

private theorem pullback_preserves_invariant
    (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : smooth_closed_immersion_data k Y p) (D' : smooth_closed_immersion_data k Y' p')
    (φ : D'.ambient_affine_space ⟶ D.ambient_affine_space) (smooth_phi : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambient_structure_morphism = D'.ambient_structure_morphism)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    stratification_lift ψ (extract_morphism_from_property A hw k Y' p' D')
      (extract_morphism_from_property A hw k Y p D) := by
  have := smooth_phi
  exact relation_preserved_under_smooth_pullback A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem refined_support_implies_support {X : Scheme.{u}} (s : blowup_sequence X) (Z : Set ↥X)
    (h : s.cover_refinement.strata_in_set Z) : s.strata_in_set Z := by
  intro i hi x hx
  have kernel_nonzero : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.blowup_sequence_term i)) : Set ↥(s.blowup_sequence_term i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.sequence_nontrivial_center_has_preimage hi kernel_nonzero
  subst hji
  have h1 := h j (by rw [blowup_sequence.reindex_length]; exact hj) x
    (by rw [blowup_sequence.reindex_center_eq]; exact hx)
  rwa [blowup_sequence.sequence_index_composition] at h1

private theorem support_eq_of_equal_divisors {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] {S T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} (e : S = T)
    (hS : S.tower_center_condition) (hT : T.tower_center_condition) (Z : Set ↥Y)
    (h : (S.mk_tower_structure hS).strata_in_set Z) : (T.mk_tower_structure hT).strata_in_set Z := by
  subst e
  exact h

private theorem divisor_implies_quasi_compact {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma := by
  rw [← D.comp_eq]
  infer_instance

theorem filtration_below_bound_is_top
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma) (t : ℕ)
    (ht : t < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length) :
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).kernel_ideal_sheaf t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma := divisor_implies_quasi_compact D
  have hiso := open_immersion_smooth_transfer.stratification_property_holds open_immersion_smooth_transfer.valuation_axioms_applied_to_vanishing_ideal hres hB delta_bound_hypothesis
    (open_immersion_smooth_transfer.filtration_property_holds (extract_resolution_object hres delta_bound_hypothesis)) k Y indexed_family_pullback_along_sigma D
  have hle : t ≤ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length := le_of_lt ht
  have h_noetherian_adjoin : NoetherianSpace
      ↥((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_subscheme t) :=
    nash_blowing_up_data.stage_scheme_is_noetherian _
      (nash_blowing_up_data.noetherian_at_index (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis))) t hle
  have hopen : IsOpen ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).union_of_family t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := nash_blowing_up_data.support_subset_preimage
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) t hy
  have h2 : y ∈ (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).union_of_family t :=
    open_immersion_smooth_transfer.support_implies_stratum_membership hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht y h1
  have h3 := nash_blowing_up_data.support_in_open_set
    (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)) t h_noetherian_adjoin hopen hy
  rw [nash_blowing_up_data.complement_open_eq, nash_blowing_up_data.closure_equals_union] at h3
  exact h3 h2

theorem center_below_bound_is_top
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma)
    (hbl : (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_center_condition) (t : ℕ)
    (ht : t < (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).edge_length) :
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).mk_tower_structure hbl).center t = ⊤ := by
  rw [nash_blowing_up_data.center_eq_base, nash_blowing_up_data.ideal_sheaf_data_unfold,
    filtration_below_bound_is_top hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem center_filtration_length_zero
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma)
    (hbl : (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_center_condition) :
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).mk_tower_structure hbl).first_boundary_ge_length = 0 := by
  by_contra kernel_nonzero
  have h0 : 0 < ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).mk_tower_structure hbl).first_boundary_ge_length :=
    Nat.pos_of_ne_zero kernel_nonzero
  have h1 := blowup_sequence.boundary_below_length_before_critical _ h0
  have h2 := blowup_sequence.center_ne_top_below_length _ h0
  rw [nash_blowing_up_data.tower_structure_length] at h1
  exact h2 (center_below_bound_is_top hres hB delta_bound_hypothesis D aeval_homogeneous_scaling_span_integrality_transcendence hbl _ h1)

private theorem support_contains_nonempty_open
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    (hA : ideal_sheaf_construction_axioms (extract_resolution_object hres delta_bound_hypothesis))
    (hw : property_holds_for_all_data (extract_resolution_object hres delta_bound_hypothesis))
    (h_smooth_27 : smooth_implies_smooth_resolution_exists.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFinitePresentation indexed_family_pullback_along_sigma]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) :
    (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).strata_in_set
      (↑(singular_locus_closed indexed_family_pullback_along_sigma) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus indexed_family_pullback_along_sigma) : Set ↥Y) := by
    by_contra h
    exact hns ((singular_locus_complement indexed_family_pullback_along_sigma _).mpr h)
  obtain ⟨W, h_witness_98, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus indexed_family_pullback_along_sigma).isOpen
  have cont_diff_at :
      D.emb
        ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x)
        ∈ W := by
    have h2 :
        (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', h_u_prime_2, h_x_in_u, u_prime_exists⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.ambient_affine_space)
      (show D.emb
          ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x)
          ∈ (⟨W, h_witness_98⟩ : D.ambient_affine_space.Opens) from cont_diff_at)
  obtain ⟨r, hr⟩ := h_u_prime_2
  have hyV : (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x ∈
      D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r := by
    have h3 :
        D.emb
          ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x)
          ∈ D.ambient_affine_space.basicOpen r := by
      rw [hr]; exact h_x_in_u
    exact h3
  have h_approx_bound_11 : (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus indexed_family_pullback_along_sigma := by
    intro z hz
    have h3 : D.emb z ∈ D.ambient_affine_space.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := u_prime_exists h3
    rw [hW] at h5
    exact h5
  have h_affine_open_4 : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.ambient_affine_space).basicOpen r).preimage D.emb
  have smooth_subscheme_comp : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι ≫ indexed_family_pullback_along_sigma) :=
    smooth_locus_composition indexed_family_pullback_along_sigma _ h_approx_bound_11
  have h_quasi_compact_4 : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι ≫ indexed_family_pullback_along_sigma) :=
    inferInstance
  have hlen0 : (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k
      (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι ≫ indexed_family_pullback_along_sigma) (restrict_divisor_cover D h_smooth_27 r)).length = 0 := by
    rw [extracted_morphism_computation, affine_chart_smoothness_compat, blowup_sequence.reindex_length]
    exact center_filtration_length_zero hres hB delta_bound_hypothesis (restrict_divisor_cover D h_smooth_27 r) smooth_subscheme_comp _
  have hps := pullback_preserves_invariant (extract_resolution_object hres delta_bound_hypothesis) hA hw k Y
      (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).toScheme indexed_family_pullback_along_sigma
      ((D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι ≫ indexed_family_pullback_along_sigma) D (restrict_divisor_cover D h_smooth_27 r)
      (D.ambient_affine_space.basicOpen r).ι (open_immersion_smooth_ideal_sheaf_smooth_resolution (D.ambient_affine_space.basicOpen r))
      (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.ambient_affine_space.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hps
  have base_point_in_range :
      (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', x_prime_exists⟩ := base_point_in_range
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι)
      (g := (extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i)
      x' x x_prime_exists
  have hex : ∃ w, w ∈
      (((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι
          ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι
            ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion
              i))).support) : Set _) := by
      rw [ideal_sheaf_smooth_resolution.support_comap_eq_preimage]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient_affine_space.basicOpen r).ι
          ((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).stratum_inclusion i)) z
          ∈ (↑((extract_morphism_from_property (extract_resolution_object hres delta_bound_hypothesis) hw k Y indexed_family_pullback_along_sigma D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem center_support_contains_open
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hB : (build_resolution_data hres).tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u})
    (hA : ideal_sheaf_construction_axioms (extract_resolution_object hres delta_bound_hypothesis))
    (hw : property_holds_for_all_data (extract_resolution_object hres delta_bound_hypothesis))
    (h_smooth_27 : smooth_implies_smooth_resolution_exists.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFinitePresentation indexed_family_pullback_along_sigma]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (hbl : (D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).tower_center_condition) :
    ((D.extend_data_with_ambient (extract_resolution_object hres delta_bound_hypothesis)).mk_tower_structure hbl).strata_in_set
      (↑(singular_locus_closed indexed_family_pullback_along_sigma) : Set ↥Y) := by
  apply refined_support_implies_support
  have h := support_contains_nonempty_open hres hB delta_bound_hypothesis hA hw h_smooth_27 D
  rw [extracted_morphism_computation] at h
  exact h

theorem main_compatibility_composition :
    property_holds_ideal_sheaf_smooth_resolution_5.{u} canonical_field_extension affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness canonical_ext_has_ideal_sheaf_smooth_resolution_4 := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  unfold ideal_sheaf_smooth_resolution.affine_embedding_data.closed_set_membership
  have h_prop_11 :
      ((construct_data_from_choices affine_closed_immersion_into_affine_space affine_space_smooth_covering_property affine_space_smoothness
          k Y indexed_family_pullback_along_sigma).extend_data_with_ambient canonical_field_extension).tower_center_condition :=
    canonical_ext_has_ideal_sheaf_smooth_resolution_3 k Y indexed_family_pullback_along_sigma _
  have key := center_support_contains_open main_result_267
    field_extension_membership minimal_support_prop_holds
    (resolution_object_satisfies_property main_result_267 field_extension_membership
      minimal_support_prop_holds
      (main_result_ideal_sheaf_smooth_resolution_2 (build_resolution_data main_result_267) field_extension_membership))
    canonical_ext_has_ideal_sheaf_smooth_resolution_3 smooth_implies_smooth_resolution_exists_proof
    (construct_data_from_choices affine_closed_immersion_into_affine_space affine_space_smooth_covering_property affine_space_smoothness
      k Y indexed_family_pullback_along_sigma) h_prop_11
  rw [← affine_embedding_data.morphism_preserved_under_equiv]
  exact support_eq_of_equal_divisors
    (constructed_data_extension_agrees canonical_field_extension affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness k Y indexed_family_pullback_along_sigma) h_prop_11 _ _ key

end ideal_sheaf_smooth_resolution
