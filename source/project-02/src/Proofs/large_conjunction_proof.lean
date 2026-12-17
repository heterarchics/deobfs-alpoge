import Proofs.constrained_solution_lattice

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

theorem core_conjunction (h1 : graded_trace_bound_from_lattice_axioms) (h2 : implication_prop_a_b_to_c) (h3 : implication_prop_a_b_d_to_e) (h4 : implication_prop_f_g_to_h) (h5 : implication_prop_f_g_to_i) (reduction_coordinate_height_dichotomy : prop_chain_to_ac)
    (h7 : implication_prop_f_g_to_j) (z_sub_x_ne_zero : generator_valuation_from_setup_and_skeleton) (h_sub_ne_zero : pushforward_membership_from_setup_and_skeleton) (eval_sum_result_2 : implication_to_result) (hd_one_one : bracketing_condition_from_setup_and_skeleton) (h12 : galois_equivariance_from_lattice_axioms)
    (h13 : linear_independence_from_norm_bound_implies_main_conjecture) (one_minus_s_sq : wronskian_decay_from_lattice_axioms) (h_pow_le_3 : prop_m_implication_chain_h_to_conclusion) (pow_k_eq_16 : prop_i_implication_chain_six_hypotheses) (apply_bound_lemma : prop_j_implication_chain_five_hypotheses) (one_le_pow_eighteen : order_prop_single)
    (u_pow_pos : prop_k_implication_chain_six_hypotheses) (h_pow_le_pow_9 : prop_l_implication_chain_four_hypotheses) (h21 : prop_m_implication_chain_eight_hypotheses) (G : setup_hypotheses_bundle) (K : skeleton_structure) :
    bundled_prop_structure_with_evaluation_and_reduction ∧ (combined_coverage_property → valuation_growth_and_submultiplicativity) :=
  have ev := h1 G.def_X
  have product_gaussian_measure := h2 G.def_X K.skel ev
  have rr := h3 G.def_X K.skel product_gaussian_measure
  have re := h4 G K
  have full_step_window_sub := h7 G K
  have cn := z_sub_x_ne_zero G K full_step_window_sub
  have instance_schmidt_bass_valuation_theory_3 := eval_sum_result_2 G K re cn (h_sub_ne_zero G K full_step_window_sub) rr
  have mv := h12 G.def_X
  ⟨⟨instance_schmidt_bass_valuation_theory_3.1, rr, instance_schmidt_bass_valuation_theory_3.2, hd_one_one G K full_step_window_sub cn, ev, product_gaussian_measure, re, reduction_coordinate_height_dichotomy G K product_gaussian_measure re (h5 G K), full_step_window_sub, cn, mv⟩, fun N =>
    have nu := apply_bound_lemma G K N cn
    have hb := u_pow_pos G mv (h13 G.combined_axioms) nu one_le_pow_eighteen
    h21 G mv (h13 G.combined_axioms) (pow_k_eq_16 G K N cn (one_minus_s_sq G.def_X) (h_pow_le_3 G K.gaussSum)) nu one_le_pow_eighteen hb (h_pow_le_pow_9 G mv nu hb)⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
