import Mathlib
import Background.filtration_nontrivial_index
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.smooth_invariant_properties
import Background.smooth_base_change_finite_type
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_implies_smooth_resolution_exists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → tale_covering_condition q []

theorem smooth_implies_smooth_resolution_exists_proof : smooth_implies_smooth_resolution_exists.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact smooth_global_condition q

theorem resolution_construction (A : smooth_ideal_sheaf_data_family.{u}) (h : property_holds_for_all_data A) :
    (extract_morphism_from_property A h).resolution_centers_nontrivial := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.extend_data_with_ambient A).mk_tower_structure (h k Y p D)).cover_refinement.length := hi
  exact blowup_sequence.reindex_center_ne_top _ hi'

theorem resolution_construction_compatibility (A : smooth_ideal_sheaf_data_family.{u}) (h : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hw : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence) :
    (extract_morphism_from_property A h).resolution_from_algorithm_and_constructor (wrap_construction_as_family h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence) =
      extract_morphism_family A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence hw := by
  funext k _ _ Y p _ _ _ _
  rw [resolution_algorithm_type.resolution_from_algorithm_and_constructor_apply, family_unfolds_to_construction]
  exact extracted_morphism_equals_canonical A h h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence hw k Y p

end ideal_sheaf_smooth_resolution

end
