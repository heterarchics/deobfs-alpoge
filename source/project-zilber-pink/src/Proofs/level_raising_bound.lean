import Proofs.computable_fiber_bound
import Proofs.eigenform_local_section_existence
import Proofs.bounded_pseudoinverse_quotient
import Proofs.power_bound_classification
import Proofs.bounded_height_eigenform_2

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open automorphic_transfer_framework fast_growing_bounds_algebraic.B
theorem quadratic_form_reverse_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) (fiber_norm_scaling : m_def_14) (go : good_triples_height.main_prop_statement_good_triples_height) (li : bounded_coefficient_growth) (matrix_map_subtype : bounded_evaluation_scheme) (sp : refinement_existence) (j_sigma_mul_epsilon_sigma : existence_of_special_jacobian) (mu : bounded_fiber_membership) :
    ∀ F, fast_growing_bounds_algebraic.fast_growing_structure F → backward_bound_from_compatible_group F :=
  result_bounded_height_polynomials_and_eigenform_existence a.b.hB1 a.l.pair_product_compat (prod_fst_x a go mu) (main_result x.lv go matrix_map_subtype sp j_sigma_mul_epsilon_sigma mu) (signed_sup_helper li) (final_classification a x property_N fiber_norm_scaling)
end diophantine_approximation_bounds_7.direct_sum_decomposition
