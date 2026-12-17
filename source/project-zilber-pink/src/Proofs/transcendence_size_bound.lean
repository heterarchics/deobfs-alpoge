import Proofs.group_property_bounds
import Proofs.lie_algebra_bounded_decomposition_2
import Proofs.bounded_point_height

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem pair_height_add (h : existence_of_polynomial_representation) : bilinear_ideal_membership_condition := S.matrix_entry_bound_pair (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (theta_transformation_product_from_structure ⟨⟩) (base_implies_main_from_structure ⟨⟩) good_triples_structure_bound h

theorem size (g M r : ℕ) (𝔲 : theta_series_lie_algebra.Sub r) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (R : ℕ) (l : OpSubgroupStructure 9 g M) (f : size_bound_condition_good_triples_height g r M R) :
    D.bound_predicate (theta_series_lie_algebra.extended_siegel_domain g r) (approximation_growth_bounds.E 9 R) :=
  theta_series_lie_algebra.pade_approximation_main.diophantine_approximation_from_size_bounds (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) D (f.tower_one_lower_bound l).1 (f.tower_one_lower_bound l).2.1 (f.tower_one_lower_bound l).2.2.1

end good_triples_height.J
