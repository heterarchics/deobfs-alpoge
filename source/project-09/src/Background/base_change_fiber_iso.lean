import Mathlib
import Background.affine_space_coordinates
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.affine_space_reindex_iso
import Background.smooth_base_change_finite_type
import Background.closed_immersion_resolution
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem base_change_iso_to_affine_space (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : base_change_along_field_ext (affine_space_projection k n) K ≅ affine_space K n,
      e.hom ≫ affine_space_projection K n = base_change_projection_to_SpecK (affine_space_projection k n) K := by
  have h1 : IsPullback (base_change_projection_to_X (affine_space_projection k n) K)
      (base_change_projection_to_SpecK (affine_space_projection k n) K) (affine_space_projection k n)
      (spec_field_extension k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (spec_field_extension k K))
      (affine_space_projection K n) (affine_space_projection k n) (spec_field_extension k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (spec_field_extension k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def base_change_iso (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    base_change_along_field_ext (affine_space_projection k n) K ≅ affine_space K n :=
  (base_change_iso_to_affine_space k K n).choose

@[simp]
theorem base_change_iso_commutes (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (base_change_iso k K n).hom ≫ affine_space_projection K n =
      base_change_projection_to_SpecK (affine_space_projection k n) K :=
  (base_change_iso_to_affine_space k K n).choose_spec

theorem base_change_iso_commutes_with_morphism (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (base_change_iso k K n).hom ≫ affine_space_projection K n ≫ g =
      base_change_projection_to_SpecK (affine_space_projection k n) K ≫ g := by
  rw [← Category.assoc, base_change_iso_commutes]

private theorem fiber_construction_ambient_space_equals_base_change
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (existence_of_differentiable_determinant_function : gen_generic_preservation
      (Scheme.Hom.ker ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_closed_data_base_change_morphism K)))
    (h_tale_covering_5 : tale_covering_condition
      (base_change_projection_to_SpecK (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_structure_morphism K) []) :
    ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5).ambient_affine_space =
      base_change_along_field_ext (affine_space_projection k (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))) K :=
  rfl

def fiber_iso_base_change_fin
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (existence_of_differentiable_determinant_function : gen_generic_preservation
      (Scheme.Hom.ker ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_closed_data_base_change_morphism K)))
    (h_tale_covering_5 : tale_covering_condition
      (base_change_projection_to_SpecK (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_structure_morphism K) []) :
    ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5).ambient_affine_space ≅
      affine_space K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose)) :=
  eqToIso (fiber_construction_ambient_space_equals_base_change h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k K Y indexed_family_pullback_along_sigma existence_of_differentiable_determinant_function h_tale_covering_5) ≪≫
    base_change_iso k K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))

private theorem fiber_iso_composes_with_projection_correctly
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (existence_of_differentiable_determinant_function : gen_generic_preservation
      (Scheme.Hom.ker ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_closed_data_base_change_morphism K)))
    (h_tale_covering_5 : tale_covering_condition
      (base_change_projection_to_SpecK (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_structure_morphism K) []) :
    (fiber_iso_base_change_fin h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k K Y indexed_family_pullback_along_sigma existence_of_differentiable_determinant_function h_tale_covering_5).hom ≫
        affine_space_projection K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose)) =
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5).ambient_structure_morphism := by
  have h2 : (base_change_iso k K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))).hom ≫
      affine_space_projection K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose)) =
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5).ambient_structure_morphism :=
    base_change_iso_commutes k K _
  have h3 : (𝟙 (base_change_along_field_ext (affine_space_projection k (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))) K) ≫
        (base_change_iso k K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))).hom) ≫
      affine_space_projection K (ULift.{u, 0} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose)) =
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5).ambient_structure_morphism := by
    rw [Category.id_comp]
    exact h2
  exact h3

def build_closed_immersion_data_from_fiber
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (existence_of_differentiable_determinant_function : gen_generic_preservation
      (Scheme.Hom.ker ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_closed_data_base_change_morphism K)))
    (h_tale_covering_5 : tale_covering_condition
      (base_change_projection_to_SpecK (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ambient_structure_morphism K) []) :
    closed_immersion_data
      ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5) :=
  build_closed_immersion_data aeval_homogeneous_scaling_span_integrality_transcendence
    ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).divisor_extend_base_field K existence_of_differentiable_determinant_function h_tale_covering_5)
    (h_next_component k Y indexed_family_pullback_along_sigma).choose
    (fiber_iso_base_change_fin h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k K Y indexed_family_pullback_along_sigma existence_of_differentiable_determinant_function h_tale_covering_5)
    (fiber_iso_composes_with_projection_correctly h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k K Y indexed_family_pullback_along_sigma existence_of_differentiable_determinant_function h_tale_covering_5)

end ideal_sheaf_smooth_resolution

end
