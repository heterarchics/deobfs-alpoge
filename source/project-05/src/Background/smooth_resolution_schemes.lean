import Mathlib
import Background.proper_ideal_sheaf_cover
import Background.ideal_sheaf_open_immersion
import Background.center_subscheme_telescope
import Background.smooth_locus_divisors
import Background.affine_scheme_morphism
import Background.irreducible_closed_embedding
import Background.ideal_sheaf_support_6
import Background.affine_space_smoothness
import Background.stratification_smooth_resolution
import Background.affine_embedding_tower
import Background.generic_point_stratification
import Background.scheme_support_membership
import Background.smooth_relative_dimension
import Background.canonical_field_extension
import Background.good_resolution_criterion
import Background.scheme_morphism_aptop
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem char_zero_affine_reduced_finite_type_property (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    is_good_resolution k Y p (canonical_resolution_data k Y p) := by
  have hiso : all_stages_open canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness :=
    field_ext_satisfies_property canonical_field_extension.{u}
      canonical_ext_has_ideal_sheaf_smooth_resolution_2
  have h_tau_5 : property_holds_ideal_sheaf_smooth_resolution_3 canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness :=
    main_construction_exists_ideal_sheaf_smooth_resolution canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness
  have h_closed_membership : property_holds_ideal_sheaf_smooth_resolution_5 canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness canonical_ext_has_ideal_sheaf_smooth_resolution_4 :=
    main_compatibility_composition
  show is_good_resolution k Y p
    (extract_morphism_family canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness canonical_ext_has_ideal_sheaf_smooth_resolution_4 k Y p)
  exact main_theorem_universal canonical_field_extension.{u} affine_closed_immersion_into_affine_space
    affine_space_smooth_covering_property affine_space_smoothness canonical_ext_has_ideal_sheaf_smooth_resolution_4
    (filtration_satisfies_property_2 canonical_field_extension.{u}
      canonical_ext_has_ideal_sheaf_smooth_resolution_5 affine_closed_immersion_into_affine_space affine_space_smooth_covering_property
      affine_space_smoothness)
    h_tau_5
    (holds_ideal_sheaf_smooth_resolution_3 canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    h_closed_membership
    (main_property_holds_ideal_sheaf_smooth_resolution canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    (filtration_satisfies_property canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    (stratification_conclusion canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness hiso h_tau_5
      canonical_ext_has_ideal_sheaf_smooth_resolution_4 h_closed_membership)
    (main_result_1_ideal_sheaf_smooth_resolution canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    (main_result_2_ideal_sheaf_smooth_resolution canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    (main_result_3_ideal_sheaf_smooth_resolution_3 canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    smooth_inductive_condition_holds normalized_blowup_is_proper k Y p

theorem holds_ideal_sheaf_smooth_resolution_4 :
    resolution_exists.{u} :=
  resolution_criterion_from_data canonical_field_extension.{u}
    affine_closed_immersion_into_affine_space affine_space_smooth_covering_property affine_space_smoothness
    canonical_ext_has_ideal_sheaf_smooth_resolution_5
    canonical_ext_has_ideal_sheaf_smooth_resolution_3
    canonical_ext_has_ideal_sheaf_smooth_resolution_4
    instance_ideal_sheaf_smooth_resolution_2
    char_zero_affine_reduced_finite_type_property

theorem holds_ideal_sheaf_smooth_resolution_5 :
    weak_resolution_exists.{u} := by
  obtain ⟨R, hR, _, _⟩ := holds_ideal_sheaf_smooth_resolution_4.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).top_stratum_inclusion, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end ideal_sheaf_smooth_resolution
