import Mathlib
import Background.stalk_ideal_germ
import Background.smooth_invariant_properties
import Background.nash_blowing_up_generic
import Background.stratification_admissibility
import Background.closed_immersion_pullback
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.center_subscheme_telescope
import Background.noetherian_scheme_filtration
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem irreducible_subset_union_closed {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem irreducible_subset_finite_union_closed {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ h_support_subset_2
    obtain ⟨x, hx⟩ := hs.1
    have hx' := h_support_subset_2 hx
    simp at hx'
  · intro a G _ ih h_psi_prop_2 h_support_subset_2
    have a_is_closed : IsClosed a := h_psi_prop_2 a (Finset.mem_insert_self a G)
    have all_z_is_closed : ∀ Z ∈ G, IsClosed Z := fun Z morphism_evaluation_at_points => h_psi_prop_2 Z (Finset.mem_insert_of_mem morphism_evaluation_at_points)
    have h_closure_eq_2 : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z morphism_evaluation_at_points => all_z_is_closed Z morphism_evaluation_at_points)
    have h_ball_subset_4 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := h_support_subset_2 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases irreducible_subset_union_closed hs a_is_closed h_closure_eq_2 h_ball_subset_4 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, morphism_evaluation_at_points, h_coeff_bounded_3⟩ := ih all_z_is_closed hh
      exact ⟨Z, Finset.mem_insert_of_mem morphism_evaluation_at_points, h_coeff_bounded_3⟩

theorem irreducible_covered_by_finite_closed_union_ideal_sheaf_smooth_resolution_2 {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, morphism_evaluation_at_points, evaluation_property⟩ :=
    irreducible_subset_finite_union_closed hs hF.toFinset
      (fun Z morphism_evaluation_at_points => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat Z (hF.mem_toFinset.mp morphism_evaluation_at_points))
      (by
        intro y hy
        obtain ⟨Z, h_witness_33, poly_arg_vanishes⟩ := hsub hy
        refine ⟨Z, ?_, poly_arg_vanishes⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using h_witness_33)
  exact ⟨Z, hF.mem_toFinset.mp morphism_evaluation_at_points, evaluation_property⟩

private theorem closed_embedding_open_preimage_lift {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem closed_embedding_preirreducible_preimage {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (aeval_eq_scaled : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu boolean_component_weight transcendence_basis_implies_intermediate_field_generation integrality_under_hasse_derivative_property
  obtain ⟨U, hU, h_decomposition_3⟩ := closed_embedding_open_preimage_lift hf hu
  obtain ⟨V, hV, prime_spec⟩ := closed_embedding_open_preimage_lift hf boolean_component_weight
  obtain ⟨x, hxt, hxu⟩ := transcendence_basis_implies_intermediate_field_generation
  obtain ⟨y, specialization_transfer_preservation_polynomial_evaluation_and_n, hyv⟩ := integrality_under_hasse_derivative_property
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [h_decomposition_3]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [prime_spec]; exact hyv
    exact hy'
  obtain ⟨z, hzt, h_mem_u, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, specialization_transfer_preservation_polynomial_evaluation_and_n, hyV⟩
  obtain ⟨w, rfl⟩ := aeval_eq_scaled hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := h_mem_u
    rw [h_decomposition_3] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [prime_spec] at hw
    exact hw

theorem closed_embedding_irreducible_preimage {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (aeval_eq_scaled : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, closed_embedding_preirreducible_preimage hf aeval_eq_scaled ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := aeval_eq_scaled hz
  exact ⟨w, hz⟩

theorem filtration_component_subset_irreducible_components (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_nash_blowing_up_tower i ⊆
      irreducibleComponents ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i) := by
  intro C hC
  exact (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).1

theorem filtration_component_is_closed_embedding (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_ideal_data i).subschemeι

theorem filtration_component_range_equals_union (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length) :
    Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base =
      ⋃₀ ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_nash_blowing_up_tower i) := by
  have h_integrality_2 : TopologicalSpace.NoetherianSpace
      ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i) :=
    nash_blowing_up_data.stage_scheme_is_noetherian ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A)
      (open_immersion_smooth_transfer.stratified_cover_pieces_noetherian (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base =
      (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_ideal_data i).support :
        Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_ideal_data i)
  rw [h1, affine_embedding_data.vanishing_ideal_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    affine_embedding_data.closure_equals_union, affine_embedding_data.union_of_family_eq]

theorem filtration_satisfies_property_2 (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    property_holds_ideal_sheaf_smooth_resolution_2 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  show (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_ideal_seq
      (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length = ⊤
  have htop : (open_immersion_smooth_transfer.embed_ideal_data k Y indexed_family_pullback_along_sigma (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A).ideal
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A).edge_length = ⊤ := by
    have h := hA.ideal_sheaf_axiom k (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_affine_space
      (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_structure_morphism
      (AlgebraicGeometry.Scheme.Hom.ker (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).emb)
      (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).gen_preservation
      ([] : List (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_affine_space.IdealSheafData)
      (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tale_covering_cond
    rw [tower_resolution_data.terminal_ideal_unfold] at h
    exact h
  have hno : ∀ C : Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length),
      C ∉ irreducibleComponents ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have h_is_closed_tower : IsClosed (⇑(((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A).tower_subscheme_inclusion
        ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A).edge_length).base '' C) :=
      (nash_blowing_up_data.base_map_is_closed_embedding
        ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, add_order_eq_n⟩ := open_immersion_smooth_transfer.stratification_index_valid (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A).edge_length le_rfl C hC ξ hξ h_is_closed_tower
    rw [htop] at add_order_eq_n
    have height_zero_one_bound : (0 : ℕ∞) = 1 := (ideal_sheaf_order_top_zero _).symm.trans add_order_eq_n
    simp at height_zero_one_bound
  have : IsEmpty ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme
      (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_ideal_seq
      (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length).support :
      Set ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hsupp

theorem filtration_satisfies_property (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    property_holds_ideal_sheaf_smooth_resolution_7 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ i hi j hj C hC h_coset_subset
  have hle : i ≤ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length := le_of_lt hi
  have h_integrality_2 : TopologicalSpace.NoetherianSpace
      ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i) :=
    nash_blowing_up_data.stage_scheme_is_noetherian ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A)
      (open_immersion_smooth_transfer.stratified_cover_pieces_noetherian (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base :=
    filtration_component_is_closed_embedding A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i
  have hrange : Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base =
      ⋃₀ ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_nash_blowing_up_tower i) :=
    filtration_component_range_equals_union A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i hi
  have h_good_components : (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_nash_blowing_up_tower i ⊆
      irreducibleComponents ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i) :=
    filtration_component_subset_irreducible_components A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i
  have hfin : ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).good_irreducible_components_nash_blowing_up_tower i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset h_good_components
  have irreducible_map : IsIrreducible C := hC.1
  have aux_claim_3 :
      IsIrreducible (⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base '' C) :=
    irreducible_map.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, h_c0_bound, witness_cubic⟩ :=
    irreducible_covered_by_finite_closed_union_ideal_sheaf_smooth_resolution_2 aux_claim_3 hfin
      (fun Z morphism_evaluation_at_points => isClosed_of_mem_irreducibleComponents _ (h_good_components morphism_evaluation_at_points))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have c0_irreducible : C₀ ∈ irreducibleComponents
      ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme i) := h_good_components h_c0_bound
  have h_main_claim_3 :
      C₀ ⊆ Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem h_c0_bound
  have hpre : IsIrreducible
      (⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base ⁻¹' C₀) :=
    closed_embedding_irreducible_preimage hfemb h_main_claim_3 c0_irreducible.1
  have h_c_subset_support : C ⊆ ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base ⁻¹' C₀ :=
    fun z hz => witness_cubic ⟨z, hz, rfl⟩
  have h_complexity_eq : ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre h_c_subset_support
  have h_zero_locus_prop : ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base '' C = C₀ := by
    refine Set.Subset.antisymm witness_cubic ?_
    intro z hz
    obtain ⟨w, rfl⟩ := h_main_claim_3 hz
    exact ⟨w, h_complexity_eq hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober c0_irreducible.1 (isClosed_of_mem_irreducibleComponents _ c0_irreducible)
  have h_kernel_nonzero : ξ ∈ ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base '' C := by
    rw [h_zero_locus_prop]
    exact hξ.mem
  obtain ⟨w, h_cont_diff_9, hw⟩ := h_kernel_nonzero
  have hmem : ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base ξ ∈
      ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base '' C := by
    refine ⟨w, h_cont_diff_9, ?_⟩
    show ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base
        (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).vanishing_subscheme_inclusion_nash_blowing_up_tower i).base w) =
      ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion i).base ξ
    rw [hw]
  have hx := h_coset_subset hmem
  have h_eval_lift_zero := nash_blowing_up_data.generic_point_in_predicate
    ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A)
    (open_immersion_smooth_transfer.stratified_cover_pieces_noetherian (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A) i hle
    C₀ c0_irreducible ξ hξ
  exact open_immersion_smooth_transfer.boundary_support_avoids_open_set_explicit (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A i hle
    (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_data i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx h_eval_lift_zero

end ideal_sheaf_smooth_resolution

end
