import Proofs.main_approximation_frame

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

theorem opaque_main_theorem (h1 : scalar_compat_main) (h2 : galois_invariance_main) (h3 : prod_erase_reindex) (h4 : prop_c_cone_bound_implication_chain) (h5 : place_invariance_main) (reduction_coordinate_height_dichotomy : power_series_coefficient_bound_alias)
    (h7 : recurrence_implication_chain_1) (z_sub_x_ne_zero : polynomial_integral_lower_bound_alias) (h_sub_ne_zero : loc_prop_g) (eval_sum_result_2 : valuation_subring_implication_main_approximation_theorem) (hd_one_one : loc_prop_f) (h12 : finiteness_implication)
    (h13 : wronskian_decay_from_lattice_axioms) (one_minus_s_sq : main_approximation_under_val_hypothesis) (h_pow_le_3 : valuation_power_bound) (pow_k_eq_16 : perturbation_stability_conditional) (apply_bound_lemma : finiteness_conditional_main_approximation_theorem_2) (one_le_pow_eighteen : integrality_conditional)
    (u_pow_pos : vandermonde_determinant_and_nonarchimedean_bounds) (h_pow_le_pow_9 : matrix_perturbation_conditional) (h21 : implies_to_main_conjecture_and_valuation_frame_9) (c : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation) (p : main_hypotheses_bundle_main_approximation_theorem) (v : Val.entropy_admissibility)
    (n : Val.jacobian_approximation) (q : pole_bound_property) : frame_extension_data_bundle :=
  ⟨h4 c, h5 (h1 c p) (h4 c), h7 c v n, h_sub_ne_zero v (h4 c) reduction_coordinate_height_dichotomy (h7 c v n) z_sub_x_ne_zero, hd_one_one v reduction_coordinate_height_dichotomy (h7 c v n) (eval_sum_result_2 v),
    h21 p v (u_pow_pos v q (h3 p v (h2 v)) (apply_bound_lemma v (h4 c)) (one_le_pow_eighteen p (h1 c p)))
      (h_pow_le_pow_9 v (h1 c p) (h4 c) (h_pow_le_3 p (h4 c) (eval_sum_result_2 v) (h12 v (h2 v)) (h13 v) (one_minus_s_sq v)) (pow_k_eq_16 v))⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
