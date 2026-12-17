import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.ideal_sheaf_decomposition
import Background.divisor_cover_construction
import Background.torsion_data_construction
import Background.ideal_sheaf_construction
import Background.blowup_noetherian_preservation
import Background.iso_comap_blowup

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem noetherian_preservation_instance_exists : noetherian_preservation_prop.{u} := by
  repeat intro _
  rename_i h
  exact noetherian_of_ideal_condition h

def build_resolution_data (hres : existence_of_factorization_through_closed_immersion.{u}) : borel_2.{u} where
  torsion_condition := fun T alg j =>
    ideal_sheaf_boundary_tower.hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T alg j
  borel_condition := fun T rc => resolution_main_result ideal_sheaf_data_compat_instance T rc
  h_uniform_family := fun T rc => divisor_cover_construction.node_preimage_positions ideal_sheaf_data_compat_instance T rc

def extract_resolution_object (hres : existence_of_factorization_through_closed_immersion.{u})
    (delta_bound_hypothesis : minimal_support_prop.{u}) : smooth_ideal_sheaf_data_family.{u} :=
  (build_resolution_data hres).pushforward_bundle delta_bound_hypothesis

theorem resolution_object_satisfies_property (hres : existence_of_factorization_through_closed_immersion.{u})
    (hB : (build_resolution_data hres).tower_axioms) (delta_bound_hypothesis : minimal_support_prop.{u})
    (h_next_component : closed_immersion_pushforward_compatibility.{u} (build_resolution_data hres)) :
    ideal_sheaf_construction_axioms (extract_resolution_object hres delta_bound_hypothesis) :=
  borel_2.pushforward_bundle_satisfies_pushforward_law (build_resolution_data hres) hB delta_bound_hypothesis h_next_component

end ideal_sheaf_smooth_resolution

end
