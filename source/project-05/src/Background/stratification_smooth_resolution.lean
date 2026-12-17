import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.smooth_composition_preserved
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.smooth_invariant_properties
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.center_subscheme_telescope
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem stratification_compatibility_condition_holds {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.compatibility_condition_ambient_embedding_tower := by
  intro i hi
  exact S.ideal_sheaf_data_from_embedding.boundary_chart_satisfies_condition i hi

private theorem stratification_pieces_smooth {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    ∀ i, i ≤ S.edge_length → AlgebraicGeometry.Smooth (S.stage_map_to_spec_k i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.ambient_structure_morphism := S.smooth_5
      rw [affine_embedding_data.stage_map_to_spec_k_simp, blowup_sequence.tower_iso_zero_at_zero]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.edge_length := hn
      have char_coeff_nonneg : AlgebraicGeometry.Smooth (S.chain_from_embedding.stratum_inclusion n ≫ S.ambient_structure_morphism) :=
        ih (Nat.le_of_lt hlt)
      have h_pow_le_e : locally_generated_by_chart (S.chain_from_embedding.stratum_inclusion n ≫ S.ambient_structure_morphism) (S.chain_from_embedding.center n)
          (S.ideal_sheaf_data_from_embedding.boundary n) := S.ideal_sheaf_data_from_embedding.boundary_chart_satisfies_condition n hlt
      have hb : normalized_blowup (S.chain_from_embedding.blowup_sequence_step n) (S.chain_from_embedding.center n) :=
        S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hlt
      have hres := smooth_preserved_under_composition_with_condition h_pow_le_e hb
      rw [affine_embedding_data.stage_map_to_spec_k_simp, blowup_sequence.cosimplicial_object_succ_zeroth_map, Category.assoc]
      exact hres

private theorem stratification_opaque_property_holds {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.tale_covering_condition_holds_on_chain := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.stage_map_to_spec_k 0) :=
        stratification_pieces_smooth S 0 (Nat.zero_le _)
      have h0 : S.boundary_data 0 = ([] : List (S.step_three 0).IdealSheafData) := by
        rw [affine_embedding_data.boundary_data_eq, tower_resolution_data.boundary_zero]
        rfl
      rw [h0]
      exact smooth_global_condition (S.stage_map_to_spec_k 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.edge_length := hn
      have : AlgebraicGeometry.IsNoetherian (S.step_three (n + 1)) :=
        stratification_term_noetherian S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.step_three (n + 1)) := inferInstance
      have hE : tale_covering_condition (S.chain_from_embedding.stratum_inclusion n ≫ S.ambient_structure_morphism)
          (S.ideal_sheaf_data_from_embedding.boundary n) := ih (Nat.le_of_lt hlt)
      have h_pow_le_e : locally_generated_by_chart (S.chain_from_embedding.stratum_inclusion n ≫ S.ambient_structure_morphism) (S.chain_from_embedding.center n)
          (S.ideal_sheaf_data_from_embedding.boundary n) := S.ideal_sheaf_data_from_embedding.boundary_chart_satisfies_condition n hlt
      have hb : normalized_blowup (S.chain_from_embedding.blowup_sequence_step n) (S.chain_from_embedding.center n) :=
        S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hlt
      have hres := well_ordering_preserved_under_comap
        (S.chain_from_embedding.stratum_inclusion n ≫ S.ambient_structure_morphism) (S.chain_from_embedding.blowup_sequence_step n)
        (S.chain_from_embedding.center n) (S.ideal_sheaf_data_from_embedding.boundary n) hb hE h_pow_le_e
      rw [affine_embedding_data.stage_map_to_spec_k_simp, blowup_sequence.cosimplicial_object_succ_zeroth_map, Category.assoc,
        affine_embedding_data.boundary_data_eq, S.ideal_sheaf_data_from_embedding.h_tower n hlt]
      exact hres

theorem main_result_1_ideal_sheaf_smooth_resolution (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    compatibility_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact stratification_compatibility_condition_holds (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)

theorem main_result_2_ideal_sheaf_smooth_resolution (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    smoothness_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact stratification_pieces_smooth (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)

theorem main_result_3_ideal_sheaf_smooth_resolution_3 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    smooth_ideal_sheaf_family_universal_property A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact stratification_opaque_property_holds (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)

end ideal_sheaf_smooth_resolution

end
