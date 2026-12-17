import Mathlib
import Background.scheme_open_cover_reduced
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace atlas_tower_lift_construction

theorem surjectivity_from_divisor_existence (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses)
    (h : ∃ D : divisor_cover_construction.finite_open_cover_data T,
      divisor_cover_construction.valid_dichotomy_cover T D boolean_component_weight.locally_finite_type_13 (ideal_sup_weighted_product T boolean_component_weight) (multiplicity_index T)) :
    Surjective (atlas_transition_morphism T boolean_component_weight) := by
  have hc := (constructed_derivative_bound_satisfies_property T boolean_component_weight h).covers
  rw [atlas_transition_morphism_eq_mk]
  exact cover_morphism_surjective T.scheme (construct_derivative_bound T boolean_component_weight).open_cover_sets hc

end atlas_tower_lift_construction

end ideal_sheaf_smooth_resolution
