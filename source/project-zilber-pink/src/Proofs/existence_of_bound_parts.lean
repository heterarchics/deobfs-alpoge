import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula sieve_parameter_context)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem part_one (hR : aggregated_rule_error_bound) (h_matrix_eq : rel_approximation_bound) (one_point_weighted_sum_probabilistic_independence_bounds : lift_preserves_vanishing) (implies_sum_bounds : rule_evaluation_bound_local_field_graph_evaluation) (hD : bounded_rule_values)
    (h_not_le_2 : prime_bound_implies_positive) (h5 : bounded_list_sum_range) (h_mem_4 : weighted_sum_perturbation_bound_local_field_graph_evaluation_2) (hE : numeric_error_bound_inequality) : existence_of_bound_local_field_graph_evaluation := by
  intro F hF T s m hT hτ final_assembly_result hA hε hN hmN J left_kernel_of_one_minus_eps M hM h_main_3
  have hH : lie_submodule_congruence_data T s m := ⟨hT, hτ, final_assembly_result, hA, hε, hN, hmN⟩
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) left_kernel_of_one_minus_eps
  obtain ⟨q, hq, q_in_span, norm_inv_two_rat_le_one, hq_mem⟩ := hF T s m hT hτ final_assembly_result hA hε hN hmN J left_kernel_of_one_minus_eps M hM h_main_3
  have h_pos_2 : 0 < J := h_not_le_2 q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hq_mem y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, h_main_bound_2⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, fun y' hy' => ?_⟩
  have h0 := one_point_weighted_sum_probabilistic_independence_bounds T _ J q y e p y' hT hV hy'
  have hrd := h_matrix_eq T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_main_bound_2 y' hy')
  have factorial_smul_divided_power := hD T _ J q y e hT h_pos_2 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_sum_filter := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := implies_sum_bounds T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework.one_le_pow_2 (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework.one_le_pow_2 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_coeff_eq_15 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_15.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_15.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨valuation_compat_2, hC⟩ := h5 r.pl (fun f => bounded_height_framework.one_le_pow_2 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hrd r hr
  have ht := h_mem_4 r.pl (fun f => bounded_height_framework.one_le_pow_2 (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_inv_two_real_le_one h_sum_filter
  have he := hE T.k m _ r.γ s.N hk final_assembly_result hmN valuation_compat_2 hC h_diag_bound_2 h_assumption_2
  exact ht.trans (add_le_add le_rfl he)

theorem part_two (witness_exists_4 : weight_growth_bound) (h1b : rule_rank_bound) (h_abs_bound_3 : m_bound_membership) (h2b : up_preserves_bound) (c_lt_two_pow : up_atom_preserves_bound) (h_derivation_kernel : up_eval_leq_M_eval_local_field_graph_evaluation)
    (h2_applied : M_eval_leq_single_local_field_graph_evaluation) (h2f : rule_conclusion_eval_bound) (h3a : psi_lower_bound) (b_norm_bound : psi_implies_io) (inv_k_sq_cancel : main_bound_chain_1) (h_tower_rewrite : main_bound_chain_2) (main_bound_chain_3_2 : main_bound_chain_3) (leading_monomial_dom : eval_agrees_mod_pn_local_field_graph_evaluation_2)
    (h_alg_dependence_2 : lift_preserves_vanishing) (derived_qty_is_zero : main_hypothesis_bundle_local_field_graph_evaluation) (cayley_cont_result : lattice_val_rel_continuity_local_field_graph_evaluation_2) (h_cayley_continuity : main_theorem_hypotheses_local_field_graph_evaluation) (continuity_bound : weighted_sum_perturbation_bound_local_field_graph_evaluation_2) (h_numeric_error_bound : numeric_error_bound_inequality)
    (implies_sum_bounds : rule_evaluation_bound_local_field_graph_evaluation) (hD : bounded_rule_values) (h_not_le_2 : prime_bound_implies_positive) (h5 : bounded_list_sum_range) : existence_of_bound_local_field_graph_evaluation :=
  have intro_var := b_norm_bound h3a
  have operator_sum_decomp := inv_k_sq_cancel intro_var h_abs_bound_3 c_lt_two_pow h2b witness_exists_4 h1b implies_sum_bounds
  have hPl := h_tower_rewrite intro_var operator_sum_decomp h2b c_lt_two_pow witness_exists_4 h1b implies_sum_bounds h2f
  have h_is_open_w := derived_qty_is_zero witness_exists_4 h2b c_lt_two_pow h1b implies_sum_bounds
  part_one (main_bound_chain_3_2 hPl h3a h2b c_lt_two_pow witness_exists_4 h_derivation_kernel h2_applied h1b implies_sum_bounds h2f) (h_cayley_continuity leading_monomial_dom h_is_open_w cayley_cont_result) h_alg_dependence_2 implies_sum_bounds hD h_not_le_2 h5 continuity_bound h_numeric_error_bound

end bounded_height_framework.E.local_field_graph_evaluation
