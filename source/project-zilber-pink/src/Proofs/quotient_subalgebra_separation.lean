import Proofs.automorphic_form_covering
import Proofs.automorphic_transfer_chain_2
import Proofs.linear_map_determinant_props

set_option autoImplicit false
namespace automorphic_transfer_framework.Sc
theorem conditional_implication_chain_quotient_subalgebra_separation (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (property_N : structural_axioms) (gp : ring_structure_axiom) :
    separation_and_eigenvalue_conditions → embedding_existence_automorphic_transfer_framework → weight_inclusion → gamma_space_is_eigenspace := valuation_subring_scalar_mul_implies_gamma_eigenspace a y (analytic_coordinate_subalgebra.map_to_V a) d t lc weighted_matrix_sum al property_N gp (linear_map_determinant_properties.den a y property_N) (linear_map_determinant_properties.property_linear_map_determinant_properties_2 a y property_N) (linear_map_determinant_properties.imaginary_part_invariance a property_N)
end automorphic_transfer_framework.Sc
