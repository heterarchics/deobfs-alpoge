import Mathlib
import Proofs.weighted_zero_count
import Proofs.flow_regularity_lipschitz
import Proofs.weierstrass_l_submodule
import Proofs.zero_counting_cardinality
import Proofs.zero_count_bound_implication
import Proofs.poly_eval_degree
import Proofs.weighted_approximation_bounds
import Proofs.quadratic_bound_implication
import Proofs.box_finitely_supported_bound
import Proofs.taylor_derivative_bounds
import Proofs.number_field_implication
import Proofs.monomial_span_independence
import Proofs.determinant_row_norm_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main.transcendental_integrability

theorem recursive_finset : zero_count_main.cumulative_implication_chain_structure :=
  { alg := zero_count_main.A.number_field_extension_bound_main
    exit := zero_count_main.X.instance_flow_regularity
    auxiliary_existence_result := zero_count_main.B.number_field_extension_bound_implies_zero_polys_bound
    non_pivot_value := zero_count_main.main_theorem_implication_zero_count_main_2
    uniform_zero_bound_2 := zero_count_main.main_implication_chain_for_zero_counts
    lan := zero_count_main.L.taylor_remainder_bound_holds
    step := zero_count_main.non_splitting_from_weighted_sum
    norm_bound_via_real_span := zero_count_main.L.opaque_implication_chain_number_field
    det := zero_count_main.B.hypothesis_a_established
    reg := zero_count_main.H.chain_of_implications_quadratic_bound
    hyp := zero_count_main.H.four_hypothesis_chain_to_fifth_conclusion
    cardinality_bound_5 := zero_count_main.main_implication_chain_cardinality_bound
    finsupp_of_tuple := zero_count_main.existence_of_bound_via_main_result }

theorem extend_nnreal_function : zero_count_main.uniform_zero_bound ∧ zero_count_main.property_with_bound ∧ zero_count_main.false_elimination_base := zero_count_main.main_theorem_from_bundle_zero_count_main recursive_finset

end zero_count_main.transcendental_integrability
