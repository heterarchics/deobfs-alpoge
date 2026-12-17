import Mathlib
import Background.pushforward_ideal_filtration
import Background.flat_ideal_sheaf_pullback
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.base_change_fiber_iso
import Background.affine_space_reindex_iso
import Background.smooth_base_change_finite_type
import Background.flat_generalizing_map
import Background.closed_immersion_resolution
import Background.scheme_tower_limits
import Background.ideal_sheaf_localization
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure inductive_step_data_structure where
  if_then_pick : divisor_data_constructor_type.{u}
  integral_element_in_valuation_ring_monic_poly_invertibility_enve : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], closed_immersion_data (if_then_pick k Y p)
  smooth_resolution_step : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (Scheme.Hom.ker ((if_then_pick k Y p).smooth_closed_data_base_change_morphism K)))
    (h_regular_embedding_2 : tale_covering_condition (base_change_projection_to_SpecK (if_then_pick k Y p).ambient_structure_morphism K) []),
    closed_immersion_data ((if_then_pick k Y p).divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2)

theorem preserves_smooth_property (R : resolution_algorithm_type.{u})
    (C : inductive_step_data_structure.{u}) (hinv : R.resolution_property_def)
    (subfield_membership : R.base_change_descent_property)
    (h_regular_embedding_2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → tale_covering_condition q []) :
    base_change_descent_property (R.resolution_from_algorithm_and_constructor C.if_then_pick) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have h_intro_87 : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK p K) :=
    base_change_locally_of_finite_type p K
  have quasi_compact_base_change : AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK p K) :=
    base_change_quasi_compact p K
  have h_tale_covering_5 : tale_covering_condition
      (base_change_projection_to_SpecK (C.if_then_pick k Y p).ambient_structure_morphism K)
      ([] : List (base_change_along_field_ext (C.if_then_pick k Y p).ambient_structure_morphism K).IdealSheafData) :=
    h_regular_embedding_2 K (base_change_along_field_ext (C.if_then_pick k Y p).ambient_structure_morphism K)
      (base_change_projection_to_SpecK (C.if_then_pick k Y p).ambient_structure_morphism K)
      (smooth_closed_immersion_data.divisor_open_immersion_smooth (C.if_then_pick k Y p) K)
  have hsq : IsPullback (base_change_projection_to_X p K) ((C.if_then_pick k Y p).smooth_closed_data_base_change_morphism K)
      (C.if_then_pick k Y p).emb (base_change_projection_to_X (C.if_then_pick k Y p).ambient_structure_morphism K) :=
    (smooth_closed_immersion_data.divisor_is_pullback (C.if_then_pick k Y p) K).flip
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (base_change_projection_to_X (C.if_then_pick k Y p).ambient_structure_morphism K) :=
    inferInstance
  have h_quasi_compact_3 : AlgebraicGeometry.QuasiCompact (C.if_then_pick k Y p).emb := inferInstance
  have quasi_compact_morphism : AlgebraicGeometry.QuasiCompact ((C.if_then_pick k Y p).smooth_closed_data_base_change_morphism K) :=
    quasi_compact_pullback_desc hsq
  have generic_preservation : gen_generic_preservation (Scheme.Hom.ker ((C.if_then_pick k Y p).smooth_closed_data_base_change_morphism K)) := by
    rw [pullback_ker_comap_eq hsq]
    exact gen_generic_preservation.flat_preserves_gen_generic (C.if_then_pick k Y p).gen_preservation_2 _
  exact morphism_respects_complexes.tower_morphism_iso_source (subfield_membership k Y p (C.if_then_pick k Y p) K generic_preservation h_tale_covering_5)
    (hinv K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K)
      ((C.if_then_pick k Y p).divisor_extend_base_field K generic_preservation h_tale_covering_5)
      (C.if_then_pick K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K))
      (C.smooth_resolution_step k Y p K generic_preservation h_tale_covering_5)
      (C.integral_element_in_valuation_ring_monic_poly_invertibility_enve K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K)))

def build_inductive_step_data (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_tale_covering_4 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    inductive_step_data_structure.{u} where
  if_then_pick := wrap_construction_as_family h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence
  integral_element_in_valuation_ring_monic_poly_invertibility_enve := fun k _ _ Y p _ _ _ _ => closed_immersion_from_affine h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence k Y p
  smooth_resolution_step := fun k _ _ Y p _ _ _ _ K _ _ _ existence_of_differentiable_determinant_function h_tale_covering_5 =>
    build_closed_immersion_data_from_fiber h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence k K Y p existence_of_differentiable_determinant_function h_tale_covering_5

@[simp]
theorem inductive_step_data_base_construction_eq (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_tale_covering_4 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    (build_inductive_step_data h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence).if_then_pick = wrap_construction_as_family h_next_component h_tale_covering_4 aeval_homogeneous_scaling_span_integrality_transcendence :=
  rfl

end ideal_sheaf_smooth_resolution

end
