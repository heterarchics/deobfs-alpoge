import Mathlib
import Background.affine_chart_finset
import Background.smooth_invariant_properties
import Background.zero_section_affine
import Background.affine_space_smooth_res
import Background.closed_immersion_resolution
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem holds_ideal_sheaf_smooth_resolution_6 : closed_immersion_property_transfer.{u} := by
  intro k _ X X' q _ τ _ c h
  exact pointwise_smooth_chart_implies_global_codimension q τ c h

theorem affine_space_smooth_implies_base_case (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    base_case_property_ideal_sheaf_smooth_resolution.{u} := by
  intro k _ n m
  exact ⟨smooth_of_fin_sum_right aeval_homogeneous_scaling_span_integrality_transcendence k n m, smooth_of_fin_sum_left aeval_homogeneous_scaling_span_integrality_transcendence k n m⟩

theorem under_hypotheses_ideal_sheaf_smooth_resolution (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u})
    (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure) (hw : property_holds_for_all_data polynomial_data_structure) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hcmp : affine_closed_immersion_compatibility.{u}) :
    (extract_morphism_from_property polynomial_data_structure hw).resolution_property_def :=
  divisor_invariant_functorial polynomial_data_structure hAlg hw aeval_homogeneous_scaling_span_integrality_transcendence hcmp
    holds_ideal_sheaf_smooth_resolution_6 (affine_space_smooth_implies_base_case aeval_homogeneous_scaling_span_integrality_transcendence)

end ideal_sheaf_smooth_resolution

end
