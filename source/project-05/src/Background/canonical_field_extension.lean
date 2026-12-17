import Mathlib
import Background.proper_ideal_sheaf_cover
import Background.noetherian_preservation
import Background.ideal_sheaf_restriction_2
import Background.affine_space_coordinates
import Background.smooth_resolution_pullback
import Background.smooth_base_change_finite_type
import Background.flat_quasiconvex_compatibility
import Background.smooth_morphism_factorization
import Background.nash_blowing_up_generic
import Background.stratification_admissibility
import Background.ideal_sheaf_valuation
import Background.smooth_ideal_transfer
import Background.vanishing_ideal_sheaf
import Background.smooth_base_change
import Background.borel_dimension_induction
import Background.resolution_inductive_hypotheses
import Background.resolution_sheaf_data
import Background.resolution_structure_exists
import Background.torsion_data_construction
import Background.ideal_sheaf_construction
import Background.kernel_radical_support
import Background.center_subscheme_telescope
import Background.affine_scheme_morphism
import Background.affine_space_smoothness
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.good_resolution_criterion

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem field_extension_membership :
    (build_resolution_data main_result_138.{u}).tower_axioms :=
  resolution_structure_exists main_result_138

noncomputable abbrev canonical_field_extension : smooth_ideal_sheaf_data_family.{u} :=
  extract_resolution_object main_result_138 minimal_support_prop_holds.{u}

theorem field_ext_satisfies_property (A : smooth_ideal_sheaf_data_family.{u}) (h : has_open_cover_property.{u} A) :
    all_stages_open.{u} A affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ i hi
  exact h k Y indexed_family_pullback_along_sigma
    (construct_data_from_choices affine_closed_immersion_into_affine_space affine_space_smooth_covering_property
      affine_space_smoothness k Y indexed_family_pullback_along_sigma) i hi

theorem holds_for_canonical_ext :
    open_immersion_smooth_transfer.stratification_admissibility_conditions open_immersion_smooth_transfer.vanishing_ideal_def.{u} canonical_field_extension.{u} := by
  have h : open_immersion_smooth_transfer.vanishing_ideal_functor.{u} = open_immersion_smooth_transfer.vanishing_ideal_def.{u} := by
    funext X T
    rw [open_immersion_smooth_transfer.vanishing_ideal_spec]
    rfl
  have h2 := open_immersion_smooth_transfer.filtration_property_holds canonical_field_extension.{u}
  rwa [h] at h2

theorem canonical_ext_has_ideal_sheaf_smooth_resolution_2 :
    has_open_cover_property.{u} canonical_field_extension.{u} :=
  open_immersion_smooth_transfer.main_conclusion_from_admissibility open_immersion_smooth_transfer.valuation_axioms_applied_to_vanishing_ideal.{u}
    main_result_138.{u} field_extension_membership minimal_support_prop_holds.{u}
    holds_for_canonical_ext.{u}

theorem canonical_ext_has_ideal_sheaf_smooth_resolution_3 :
    property_holds_for_all_data canonical_field_extension.{u} :=
  open_cover_implies_property_for_all_data canonical_field_extension.{u}
    canonical_ext_has_ideal_sheaf_smooth_resolution_2

theorem canonical_ext_has_ideal_sheaf_smooth_resolution_4 :
    universally_satisfies_condition canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness :=
  isomorphism_implies_residue_property canonical_field_extension.{u} affine_closed_immersion_into_affine_space
    affine_space_smooth_covering_property affine_space_smoothness
    (field_ext_satisfies_property canonical_field_extension.{u}
      canonical_ext_has_ideal_sheaf_smooth_resolution_2)
    (all_stages_noetherian_from_smooth_data canonical_field_extension.{u} affine_closed_immersion_into_affine_space
      affine_space_smooth_covering_property affine_space_smoothness)
    main_result_138

theorem canonical_ext_has_ideal_sheaf_smooth_resolution_5 : ideal_sheaf_construction_axioms canonical_field_extension.{u} :=
  resolution_object_satisfies_property main_result_138 field_extension_membership
    minimal_support_prop_holds
    (main_result_ideal_sheaf_smooth_resolution_2 (build_resolution_data main_result_138) field_extension_membership)

noncomputable def canonical_resolution_data : smooth_invariant_family_universe.{u} :=
  extract_morphism_family canonical_field_extension.{u} affine_closed_immersion_into_affine_space
    affine_space_smooth_covering_property affine_space_smoothness canonical_ext_has_ideal_sheaf_smooth_resolution_4

end ideal_sheaf_smooth_resolution
