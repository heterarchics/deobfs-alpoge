module
public import Proofs.recursive_height_bound_2

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain

theorem main_implication_chain_concludes_height_bound (reduce_to_single_pivot : restrict_mv_polynomial) (cut : prop_implies_chain_2) (small : size_and_coefficient_bounds) (step : main_log_height_bound_2)
    (levels : ambient_scheme_bounds) (distance_p1X_2L : recursive_sequence_exponential_bound) (delta_implies_algebraic_independence : prop_implies_chain_4) (iterative_closure : prop_implies_chain_5) (final : transcendental_integrability) : iteration_implies_main_result :=
  fun h_k_g_snd reg above => final reg above (iterative_closure (step reduce_to_single_pivot (cut h_k_g_snd) small) levels (delta_implies_algebraic_independence levels distance_p1X_2L))

end bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
