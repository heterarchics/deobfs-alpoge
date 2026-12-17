import Mathlib
import Background.blowup_factorization
import Background.borel_dimension_induction
import Background.resolution_inductive_hypotheses_2
import Background.resolution_inductive_hypotheses
import Background.resolution_sheaf_data
import Background.boundary_pair_structure
import Background.ideal_sheaf_resolution
import Background.ideal_sheaf_resolution_4
import Background.smooth_ideal_pullback
import Background.iso_comap_blowup
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem resolution_structure_construction
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (gauss_valuation_on_polynomials : ideal_sheaf_boundary_tower.resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres)
    (hG : boundary_pair_structure.{u}) :
    (build_resolution_data hres).tower_axioms where
  uniform_family_axiom := resolution_hypothesis_filtration_bound hres gauss_valuation_on_polynomials
  tower_axiom := resolution_hypothesis_filtration_convergence hres gauss_valuation_on_polynomials
  h_tower_axiom := fun n A L hspec =>
    ideal_sheaf_resolution_main.spec_relation_preserved_under_truncation hG hres n A L hspec
  h_tower_axiom_2 := smooth_base_change.approx_limit_via_residual hres

theorem resolution_structure_exists
    (hres : existence_of_factorization_through_closed_immersion.{u}) :
    (build_resolution_data hres).tower_axioms :=
  resolution_structure_construction hres
    (resolution_main_property_from_data hres)
    instance_ideal_sheaf_smooth_resolution_3.{u}

end ideal_sheaf_smooth_resolution
