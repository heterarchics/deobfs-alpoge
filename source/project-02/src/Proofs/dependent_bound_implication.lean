import Proofs.valuation_reduction_bounds

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

theorem core_conjunction (h1 : hypotheses_implies_solution_conditions) (h2 : hypotheses_solution_implies_main) (h3 : main_property_alias) (h4 : hypotheses_implies_bounded_valuation) (h5 : prop_k_lattice_reduction_core) (reduction_coordinate_height_dichotomy : prop_b_implication)
    (h7 : prop_c_implication) (z_sub_x_ne_zero : cone_lift_transfer_2) (h_sub_ne_zero : prop_full_chain_to) (eval_sum_result_2 : prop_full_chain_to_conclusion) (hd_one_one : prop_g_implication_valuation_implication_chain_3) (h12 : prop_h_implication) (h13 : lift_from_setup_hypotheses)
    (one_minus_s_sq : prop_j_implication) (h_pow_le_3 : prop_c_alias_implication) (pow_k_eq_16 : prop_l_implication) (apply_bound_lemma : prop_m_implication_valuation_implication_chain_3_3) (one_le_pow_eighteen : prop_n_implication) (u_pow_pos : active_vertex_and_span_implies_span_structure)
    (h_pow_le_pow_9 : prop_i_field_extension_valuation) (h21 : implication_chain_to_from_seven_hypotheses) (blocks_eq : implication_from_to) (G : setup_hypotheses_bundle) : skeleton_structure :=
  have sk := h2 G.def_X (h1 G.def_X)
  have injective_power_product_identity := h4 G
  have reindex_multiset_element := h5 G injective_power_product_identity
  have co := h7 G
  have cl := z_sub_x_ne_zero G co
  have un := h_sub_ne_zero G injective_power_product_identity co cl
  have fa := eval_sum_result_2 G injective_power_product_identity co cl un
  have la := hd_one_one G h3 injective_power_product_identity co fa
  have va := h12 G co la
  have ge := u_pow_pos G sk co cl reindex_multiset_element.1 reindex_multiset_element.2
  have de := h_pow_le_pow_9 G sk injective_power_product_identity ge.1 ge.2
  ⟨sk, h3, reindex_multiset_element.2, co, fa, one_minus_s_sq G co la va, h_pow_le_3 G co cl fa, apply_bound_lemma G co fa va (pow_k_eq_16 G co fa), one_le_pow_eighteen G co cl fa, de,
    h21 G sk injective_power_product_identity (reduction_coordinate_height_dichotomy G injective_power_product_identity) va (h13 G co cl fa) de, blocks_eq G.def_X, ge.2, injective_power_product_identity, reindex_multiset_element.1, cl, un, ge.1⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
