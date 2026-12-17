import Proofs.bounded_rule_computability

namespace bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem main_result_E_local_field_graph_evaluation (h1 : rule_evaluation_bound_local_field_graph_evaluation) (h2 : bounded_rule_values) (h3 : prime_bound_implies_positive) (h4 : approximate_sum_ratio_bound) (h5 : bounded_list_sum_range)
    (reduction_coordinate_height_dichotomy : error_term_decay_inequality_local_field_graph_evaluation_3) (h7 : parameter_inequality_chain_local_field_graph_evaluation_3) (z_sub_x_ne_zero : sigma_cubed_parameter_bounds) : bounded_height_framework_2.E.combined_property_implication := by
  intro solution_constraints FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_second_component_5, hsN, h_size_bound_5, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, final_assembly_result, h_key_result, hmN⟩ := h7 T.k (solution_constraints (20 * T.k ^ 4)) (2 * T.k * solution_constraints (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_size_bound_5
  intro J left_kernel_of_one_minus_eps M hM h_main_4
  have hJ1 : ((FP (2 * T.k * solution_constraints (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have m_le_threshold : bounded_height_framework_2.iterate_F_R M ≤ ((2 * T.k * solution_constraints (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ := hP T s (2 * T.k * solution_constraints (20 * T.k ^ 4)) hT hτ final_assembly_result h_key_result h_second_component_5 hsN hmN J hJ1 M hM m_le_threshold
  have h_pos_2 : 0 < J := h3 q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, hR⟩ := hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_6, hkp, h_last_component_40⟩ :=
    z_sub_x_ne_zero T.k (solution_constraints (20 * T.k ^ 4)) (2 * T.k * solution_constraints (20 * T.k ^ 4)) p s.N σ hk rfl h_size_bound_5 hsN h_last_obtained_2 hpq_result
  refine ⟨p, hp, s.N * σ, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, fun y' hy' => ?_⟩
  obtain ⟨h_last_bound_2, h_hs_result⟩ := hs p W ζ σ E y' h_poly_comb_prop hU h_last_component_40 hpq_result
  have h_intro_128 := hR y' hy'
  have factorial_smul_divided_power := h2 T _ J q y e hT h_pos_2 hV
  intro r hr
  obtain ⟨hS, hK, h_node_count_bound, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_coeff_eq_13 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_13.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_13.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨valuation_compat_3, hC⟩ := h5 r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_bound_4 := reduction_coordinate_height_dichotomy T.k (solution_constraints (20 * T.k ^ 4)) (2 * T.k * solution_constraints (20 * T.k ^ 4)) _ r.γ _ hk rfl h_last_bound_2 valuation_compat_3 hC h_diag_bound_2 h_assumption_2
  have h_ratio_pos : 0 < G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (solution_constraints (20 * T.k ^ 4) : ℝ) * G.rel_distance_mod_p_transference_main_2 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have ht := h4 r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S f.P)
    (fun f => bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.rel_distance_mod_p_transference_main_2 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * solution_constraints (20 * T.k ^ 4) : ℕ) : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => ⟨h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.1 (by have := (intertwining_structured_decomposition_partition_3 f hf).2.2.2.1; rw [h_node_count_bound_3]; omega),
      h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.2.2 (by rw [h_node_count_bound_3]; show 1 + 1 ≤ _; omega)⟩)
    (h_intro_128 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

end bounded_height_framework_2.E.local_field_graph_evaluation
