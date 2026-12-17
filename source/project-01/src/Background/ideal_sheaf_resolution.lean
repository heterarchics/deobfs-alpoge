import Mathlib
import Background.blowup_factorization
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.boundary_pair_structure
import Background.boundary_divisor_structure
import Background.resolution_boundary_property
import Background.resolution_data_conditions
import Background.boundary_extension_prop
import Background.scheme_closure_lift
import Background.pullback_support_ideal
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem resolution_boundary_property.instance_construction_ideal_sheaf_smooth_resolution : resolution_boundary_property.boundary_divisor_structure.{u} where
  boundary_divisor_field := main_inductive_step_ideal_sheaf_smooth_resolution_3
  torsion_good := boundary_irreducible_component_lift

theorem instance_ideal_sheaf_smooth_resolution_3 : boundary_pair_structure.{u} :=
  monomial_conditions_implies_weaker
    (monomial_factorization_conditions.boundary_property_implies_main
      (extended_boundary_divisor.extended_boundary_implies_condition
        (resolution_boundary_property.resolution_property_instance
          resolution_boundary_property.instance_construction_ideal_sheaf_smooth_resolution)))

theorem bounded_spec_imp_relation
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : full_inductive_property (fun d => d ≤ n) A B) :
    tower_induction_hypothesis (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_le A) A :=
  resolution_boundary_property.spec_relation_preserved_under_truncation
    resolution_boundary_property.instance_construction_ideal_sheaf_smooth_resolution hres n A B hspec

end ideal_sheaf_smooth_resolution

end
