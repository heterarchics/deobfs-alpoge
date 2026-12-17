import Proofs.submodule_rank_pair_property

namespace bounded_height_framework.reduced_basis_valuation.Pair

theorem core_conjunction (h1 : derivation_control_implies_transition_matrix) (h2 : prop_separation) (h3 : main_log_height_bound) (h4 : lattice_axioms_implies_extension_existence) (h5 : lattice_axioms_implies_separating_functionals) (reduction_coordinate_height_dichotomy : lattice_axioms_implies_fifth_power_submodule)
    (h7 : lattice_axioms_implies_hyperfilter_extension) (z_sub_x_ne_zero : rational_pair_aeval) (h_sub_ne_zero : combined_properties_implies_hundredth_power_rank) (eval_sum_result_2 : prop_chain_to_ac) (g : order_prop_single) (h12 : pair_implication_galois_bound) (h13 : base_implies_target_d)
    (one_minus_s_sq : prop_j_h_l_o_reduced_basis_valuation) (h_pow_le_3 : pair_implication_product_valuation_bound) (pow_k_eq_16 : pair_implication_valuation_bound_condition) (apply_bound_lemma : pair_prop_5) (one_le_pow_eighteen : pair_prop_dual) (u_pow_pos : pair_prop_core)
    (h_pow_le_pow_9 : implies_core) (c : conjecture_bundle_reduced_basis_valuation) (a : combined_axioms_bundle) (b : valuation_growth_and_submultiplicativity) (p : derivation_extension_and_trace) (s : nonnegativity_and_upper_bound) (n : bounded_depth_valuation_condition) : Core :=
  have pl := h_pow_le_3 a g (one_minus_s_sq a)
  have poly_grade := pow_k_eq_16 a (h12 c a) (h13 a) (one_minus_s_sq a) pl
  h_pow_le_pow_9 c a b s n (h_sub_ne_zero c (h3 c (h2 c (h1 c))) (h4 c) (z_sub_x_ne_zero c (h5 c) (reduction_coordinate_height_dichotomy c) (h7 c))) (eval_sum_result_2 c) (h12 c a) (h13 a) (one_minus_s_sq a) poly_grade
    (apply_bound_lemma a g (h12 c a) (h13 a) (one_minus_s_sq a) pl poly_grade) (one_le_pow_eighteen c p) (u_pow_pos c a b g (h13 a) (one_minus_s_sq a) pl poly_grade)

end bounded_height_framework.reduced_basis_valuation.Pair
