import Mathlib
import Background.smooth_invariant_properties
import Background.smooth_closed_immersion_ext
import Background.ideal_sheaf_resolution_5
import Background.smooth_resolution_pullback
import Background.smooth_base_change_finite_type
import Background.smooth_resolution_exists
import Background.ideal_sheaf_smooth
import Background.jacobian_det_smooth_res
import Background.inductive_step_data
import Background.smooth_ideal_extension
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem affine_smooth_implies_closed_immersion_extension (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    smooth_closed_immersion_extension_prop.{u} :=
  smooth_closed_immersion_extension_from_affine_smooth eval_homogeneous_scaling_integral_nullstellensatz main_result_instance_ideal_sheaf_smooth_resolution

theorem extracted_family_satisfies_open_immersion_property
    (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u}) (hS : smooth_closed_immersion_extension_prop.{u}) :
    smooth_invariant_open_immersion_property (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex) := by
  have h := ideal_extension_property_ideal_sheaf_smooth_resolution_2 (extract_morphism_from_property A hw)
    (build_inductive_step_data h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (under_hypotheses_ideal_sheaf_smooth_resolution A hAlg hw eval_homogeneous_scaling_integral_nullstellensatz hcmp)
    (construction_satisfies_property A hAlg hw)
    (resolution_construction A hw) hS eval_homogeneous_scaling_integral_nullstellensatz smooth_implies_smooth_resolution_exists_proof
  rw [inductive_step_data_base_construction_eq,
    resolution_construction_compatibility A hw h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex] at h
  exact h

theorem extracted_family_satisfies_etale_surjective_property
    (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u}) (hS : smooth_closed_immersion_extension_prop.{u}) :
    smooth_invariant_etale_surjective_property (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex) := by
  have h := ideal_extension_property_ideal_sheaf_smooth_resolution_3 (extract_morphism_from_property A hw)
    (build_inductive_step_data h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (under_hypotheses_ideal_sheaf_smooth_resolution A hAlg hw eval_homogeneous_scaling_integral_nullstellensatz hcmp)
    (construction_satisfies_property A hAlg hw)
    (resolution_construction A hw) hS eval_homogeneous_scaling_integral_nullstellensatz smooth_implies_smooth_resolution_exists_proof
  rw [inductive_step_data_base_construction_eq,
    resolution_construction_compatibility A hw h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex] at h
  exact h

theorem extracted_family_open_immersion_without_smoothness (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u}) :
    smooth_invariant_open_immersion_property (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex) :=
  extracted_family_satisfies_open_immersion_property A hAlg hw h_next_component h_tale_covering_4
    eval_homogeneous_scaling_integral_nullstellensatz hex hcmp (affine_smooth_implies_closed_immersion_extension eval_homogeneous_scaling_integral_nullstellensatz)

theorem extracted_family_etale_surjective_without_smoothness (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u}) :
    smooth_invariant_etale_surjective_property (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex) :=
  extracted_family_satisfies_etale_surjective_property A hAlg hw h_next_component h_tale_covering_4
    eval_homogeneous_scaling_integral_nullstellensatz hex hcmp (affine_smooth_implies_closed_immersion_extension eval_homogeneous_scaling_integral_nullstellensatz)

theorem ideal_sheaf_construction_has_smooth_invariant_extension (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u}) :
    base_change_descent_property (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex) := by
  have h := preserves_smooth_property (extract_morphism_from_property A hw)
    (build_inductive_step_data h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (under_hypotheses_ideal_sheaf_smooth_resolution A hAlg hw eval_homogeneous_scaling_integral_nullstellensatz hcmp)
    (construction_satisfies_property_2 A hAlg hw) smooth_implies_smooth_resolution_exists_proof
  rw [inductive_step_data_base_construction_eq,
    resolution_construction_compatibility A hw h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex] at h
  exact h

theorem smooth_morphism_preserves_ideal_sheaf_construction (A : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_tale_covering_4 : affine_space_smooth_property.{u})
    (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hex : universally_satisfies_condition A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (hcmp : affine_closed_immersion_compatibility.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFiniteType analytic_shift_preservation] [AlgebraicGeometry.QuasiCompact analytic_shift_preservation]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation) :
    stratification_lift u (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex k V analytic_shift_preservation)
      (extract_morphism_family A h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex k Y indexed_family_pullback_along_sigma) := by
  have h := smooth_morphism_ideal_extension_compatibility (extract_morphism_from_property A hw)
    (build_inductive_step_data h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz)
    (under_hypotheses_ideal_sheaf_smooth_resolution A hAlg hw eval_homogeneous_scaling_integral_nullstellensatz hcmp)
    (construction_satisfies_property A hAlg hw)
    (resolution_construction A hw)
    (affine_smooth_implies_closed_immersion_extension eval_homogeneous_scaling_integral_nullstellensatz) eval_homogeneous_scaling_integral_nullstellensatz smooth_implies_smooth_resolution_exists_proof
    k Y V indexed_family_pullback_along_sigma analytic_shift_preservation u r hu
  rw [inductive_step_data_base_construction_eq] at h
  rw [← resolution_construction_compatibility A hw h_next_component h_tale_covering_4 eval_homogeneous_scaling_integral_nullstellensatz hex,
    resolution_algorithm_type.resolution_from_algorithm_and_constructor_apply, resolution_algorithm_type.resolution_from_algorithm_and_constructor_apply]
  exact h

end ideal_sheaf_smooth_resolution
