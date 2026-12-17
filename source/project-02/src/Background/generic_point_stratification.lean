import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.smooth_invariant_properties
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_construction
import Background.center_subscheme_telescope
import Background.irreducible_closed_embedding
import Background.noetherian_scheme_filtration
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem dense_if_covers_irreducible_components {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have eta_bound : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [eta_bound]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem dense_open_contains_generic_point {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (pairwise_disjoint_2 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, h_c_exists_3, hyU⟩ := dense_set_meets_irreducible_component pairwise_disjoint_2 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have eta_bound : closure ({η} : Set X) = C := hη
    rw [eta_bound]
    exact h_c_exists_3
  obtain ⟨z, h_mem_u, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ h_mem_u

theorem continuous_map_preserves_generic_point_closed_image {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have eta_bound : closure ({η} : Set X) = C := hη
  have generic_pt_in_c : η ∈ C := by
    rw [← eta_bound]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, generic_pt_in_c, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← eta_bound]
    exact hcont

theorem closed_embedding_generic_point_maps_to_component {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (h_product_bound_7 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have eta_bound : closure ({η} : Set X) = C := hη
  have generic_pt_in_c : η ∈ C := by
    rw [← eta_bound]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [h_product_bound_7]
    exact ⟨η, rfl⟩
  obtain ⟨Z, h_witness_73, morphism_evaluation_at_points⟩ := hmem
  refine ⟨Z, h_witness_73, ?_⟩
  have z_irreducible : Z ∈ irreducibleComponents W := hF Z h_witness_73
  have h_in_closure_2 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z z_irreducible
  have z_subset_range : Z ⊆ Set.range f := by
    intro w hw
    rw [← h_product_bound_7]
    exact ⟨Z, h_witness_73, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    closed_embedding_irreducible_preimage hf z_subset_range z_irreducible.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← eta_bound]
    exact (h_in_closure_2.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr morphism_evaluation_at_points)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have h_zero_locus_prop : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset z_subset_range]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    continuous_map_preserves_generic_point_closed_image hf.continuous hη (by rw [h_zero_locus_prop]; exact h_in_closure_2)
  rwa [h_zero_locus_prop] at hgen

theorem open_embedding_generic_point_maps_to_component {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have eta_bound : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have h_f_eta_mem : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have kernel_nonzero : (E ∩ Set.range f).Nonempty := ⟨f η, h_f_eta_mem, ⟨η, rfl⟩⟩
    have h_intro_136 : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range kernel_nonzero
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have h_eta_in_preimage : η ∈ f ⁻¹' E := h_f_eta_mem
    have h_preimage_irreducible : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure h_eta_in_preimage⟩, hpre.closure⟩
    have h_c_subset_support : C ⊆ closure (f ⁻¹' E) := by
      rw [← eta_bound]
      exact closure_mono (Set.singleton_subset_iff.mpr h_eta_in_preimage)
    have h_rk_apply : closure (f ⁻¹' E) ⊆ C := hC.2 h_preimage_irreducible h_c_subset_support
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨pow_in_set, x, rfl⟩
      exact ⟨x, h_rk_apply (subset_closure pow_in_set), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← eta_bound]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := h_intro_136
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem stratification_open_immersion {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.IsOpenImmersion S.initial_map_to_Y := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) :=
    (Limits.coprod.rightUnitor (S.tower_subscheme 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.initial_map_to_Y := by
    rw [affine_embedding_data.initial_map_to_Y_eq]
    infer_instance
  infer_instance

private theorem stratification_generic_point_correspondence {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (n : ℕ) :
    n ≤ S.edge_length → ∀ (C : Set ↥(S.tower_subscheme n)),
      C ∈ irreducibleComponents ↥(S.tower_subscheme n) → ∀ η : ↥(S.tower_subscheme n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.tower_subscheme 0),
        IsGenericPoint ((S.telescope_to_zero n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.edge_length := hn
    obtain ⟨C', hC', h_ratio_well_def, -⟩ :=
      nash_blowing_up_data.irreducible_component_maps_outside_bad_locus S.extend_data_with_ambient (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, hd_exists⟩ := ih (le_of_lt hm) C' hC' ((S.subscheme_lift m).base η) h_ratio_well_def
    exact ⟨D, hD, hd_exists⟩

theorem holds_ideal_sheaf_smooth_resolution_3 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    property_holds_ideal_sheaf_smooth_resolution_4 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := noetherian_of_locally_finite_type indexed_family_pullback_along_sigma
  apply dense_if_covers_irreducible_components
  intro C hC η hη
  obtain ⟨Z, morphism_evaluation_at_points, h_eval_2⟩ :=
    closed_embedding_generic_point_maps_to_component
      (filtration_component_is_closed_embedding A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i)
      (filtration_component_subset_irreducible_components A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i)
      (filtration_component_range_equals_union A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i hi).symm hC hη
  have hZc := filtration_component_subset_irreducible_components A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i morphism_evaluation_at_points
  obtain ⟨D, hD, hd_exists⟩ :=
    stratification_generic_point_correspondence (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
      (fun j hj =>
        stratification_term_noetherian (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) j hj)
      i (le_of_lt hi) Z hZc _ h_eval_2
  have := stratification_open_immersion (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
  obtain ⟨E, hE, h_obtain_3⟩ :=
    open_embedding_generic_point_maps_to_component
      (Scheme.Hom.isOpenEmbedding
        (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).initial_map_to_Y)
      hD hd_exists
  have h_second_component_17 : Dense ((indexed_family_pullback_along_sigma.smoothLocus : Set ↥Y)) := indexed_family_pullback_along_sigma.dense_smoothLocus_of_perfectField
  have hmem := dense_open_contains_generic_point
    (U := (indexed_family_pullback_along_sigma.smoothLocus : Set ↥Y)) (indexed_family_pullback_along_sigma.smoothLocus).isOpen h_second_component_17 hE h_obtain_3
  rw [Set.mem_preimage, affine_embedding_data.stage_map_to_Y_eq]
  exact hmem

end ideal_sheaf_smooth_resolution

end
