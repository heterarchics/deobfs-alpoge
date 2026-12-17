import Mathlib
import Background.scheme_open_cover_reduced
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace atlas_tower_lift_construction

theorem surjectivity_from_divisor_existence (T : torsion_data.{u}) (ratio_le_sum_cross : T.good_hypotheses)
    (h : ∃ D : divisor_cover_construction.finite_open_cover_data T,
      divisor_cover_construction.valid_dichotomy_cover T D ratio_le_sum_cross.locally_finite_type_13 (ideal_sup_weighted_product T ratio_le_sum_cross) (multiplicity_index T)) :
    Surjective (atlas_transition_morphism T ratio_le_sum_cross) := by
  have hc := (constructed_derivative_bound_satisfies_property T ratio_le_sum_cross h).covers
  rw [atlas_transition_morphism_eq_mk]
  exact cover_morphism_surjective T.scheme (construct_derivative_bound T ratio_le_sum_cross).open_cover_sets hc

end atlas_tower_lift_construction

end ideal_sheaf_smooth_resolution
