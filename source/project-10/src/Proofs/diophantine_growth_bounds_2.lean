import Proofs.growth_condition_target
import Proofs.derived_bound_polynomial_property
import Proofs.double_exponential_tower_predicates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.eventually_rat_approximation_pow4
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial E E.scale_params E.lattice_approximation_construction
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem unique_threshold_index {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (h_spectral_bound : K ≤ Q ^ 6) (left_kernel_of_one_minus_eps : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have vandermonde_and_nonvanishing : 0 < Q := by linarith
  have eisenstein_lambert_series : 0 < J := (pow_pos vandermonde_and_nonvanishing _).trans_le left_kernel_of_one_minus_eps
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos vandermonde_and_nonvanishing _) left_kernel_of_one_minus_eps
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos vandermonde_and_nonvanishing 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos vandermonde_and_nonvanishing _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log eisenstein_lambert_series]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ h_spectral_bound K0.le vandermonde_and_nonvanishing.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem bounded_by_Q_pow_6 {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : def_lattice_approximation_construction_4 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : def_lattice_approximation_construction_2 n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : threshold_max_approximation_framework 2000 n ≤ 20 * Q := by unfold threshold_max_approximation_framework; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold def_lattice_approximation_construction_2
    omega
  have hc : def_lattice_approximation_construction_3 n ≤ 230 * Q := by unfold def_lattice_approximation_construction_3; omega
  have h₁ : def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold def_lattice_approximation_construction_4
  omega

theorem monotone_growth_bounds_diophantine {n a : ℕ} (h : n ≤ a) : def_lattice_approximation_construction_4 n ≤ def_lattice_approximation_construction_4 a := by
  unfold def_lattice_approximation_construction_4 def_lattice_approximation_construction_3 def_lattice_approximation_construction_2 threshold_max_approximation_framework
  gcongr

theorem from_growth_bounds_diophantine_2 (hL : main_existence_statement_growth_bounds_diophantine) {T : problem_data} {s : module_map_teichmuller.scale_params} {m a : ℕ} {J : ℝ}
    (hyp : local_field_graph_evaluation.wellformedness_conditions T s m) (hn : T.n ≤ a) (left_kernel_of_one_minus_eps : (base_growth_function a m : ℝ) ≤ J) :
    local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m (base_growth_function a m) J := by
  obtain ⟨deg_lex_monomial_order⟩ := G.base_case_theorem_holds
  obtain ⟨A⟩ := opaque_nonempty_from_m deg_lex_monomial_order
  obtain ⟨d⟩ := nonempty_of_type_A A
  obtain ⟨-, n0, hQ, h_size_bound_5⟩ := parameter_size_bounds hyp
  have mono := monotone_growth_bounds_diophantine hn
  have ceiling_quotient_formula : 0 < def_lattice_approximation_construction_4 T.n := by unfold def_lattice_approximation_construction_4; omega
  have low : (100 * m ^ 3) ^ (200 * def_lattice_approximation_construction_4 T.n) ≤ base_growth_function a m := Nat.pow_le_pow_right (by omega) (by omega)
  have box_set : 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_size_bound_5
    have h₁ : threshold_max_approximation_framework 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold threshold_max_approximation_framework; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_matrix_eq_2, hK, nonvanishing_log_representation⟩ := unique_threshold_index (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) ceiling_quotient_formula
    ((Nat.cast_le.2 (bounded_by_Q_pow_6 hQ h_size_bound_5)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans left_kernel_of_one_minus_eps))
  have hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_matrix_eq_2
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 box_set)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := seq_elem.simple_imp_c trivial_opaque_structure_instance T.n _ _ _ _ J t (growth_condition_implies_target hT hK nonvanishing_log_representation) hQ h_size_bound_5 h_matrix_eq_2
  obtain ⟨S, num, sigma_tendsto_at_top, sizes⟩ := hL d (gaussian_moment_pi_bound.divisibility_at_2000 d) T.n J t _ n0 hT hK nonvanishing_log_representation s₁ s₂
  exact tolerance_bound_conclusion trivial_opaque_structure_instance seq_elem ⟨num, sigma_tendsto_at_top, hQ, n0, h_size_bound_5, h_matrix_eq_2, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open local_field_graph_evaluation in
theorem from_growth_bounds_diophantine_3 {T : problem_data} {s : module_map_teichmuller.scale_params} {m Q : ℕ} {J : ℝ} (hH : wellformedness_conditions T s m) (j_squared_eq_neg_one : 0 ≤ J)
    (hF : main_sieve_existence_local_field_graph_evaluation T s m Q J) : prime_factorization_property_approximation_framework T s m Q J := by
  have intro_var := approximation_transfer_3.psi_implies_io_instance approximation_transfer_3.psi_lower_bound_instance
  have operator_sum_decomp := main_result_37 intro_var m_bound_membership_result up_atom_preserves_bound_result up_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds
  have hPl := instance_local_field_graph_evaluation intro_var operator_sum_decomp up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have hR : aggregated_rule_error_bound := main_bound_chain_three hPl approximation_transfer_3.psi_lower_bound_instance up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance approximation_transfer_3.up_eval_leq_M_eval_graph_evaluation_list_bounds approximation_transfer_3.M_eval_leq_single_graph_evaluation_list_bounds rule_rank_bound_instance
    approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have h_matrix_eq : rel_approximation_bound := approximation_transfer_3.trivial_conclusion_from_main_hypotheses eval_agrees_mod_pn_local_field_graph_evaluation_3 trivial_opaque_structure_instance.feasible_set_def lattice_val_relative_continuity
  have hT := hH.wf
  intro M hM h_main_2
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hq_mem⟩ := hF M hM h_main_2
  have h_pos : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hq_mem y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, h_main_bound_2⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, fun y' hy' => ?_⟩
  have h0 := lift_preserves_vanishing_mod_pn T _ J q y e p y' hT hV hy'
  have hrd := h_matrix_eq T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_main_bound_2 y' hy')
  have factorial_smul_divided_power := bounded_rule_values_proof T _ J q y e hT h_pos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_sum_filter := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_diag_bound, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_coeff_eq_8 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_8.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_8.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨valuation_compat_2, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hrd r hr
  have ht := weighted_sum_perturbation_bound_holds r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_inv_two_real_le_one h_sum_filter
  have he := numeric_error_bound_inequality_holds T.k m _ r.γ s.N hk hH.k hH.nilpotent_part_in_domain valuation_compat_2 hC h_diag_bound h_assumption_2
  exact ht.trans (add_le_add le_rfl he)

open local_field_graph_evaluation in
theorem implies_bounded_complexity_main : main_implication_five_arg := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := (parameter_inequality_chain_local_field_graph_evaluation_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_second_component, hsN, h_size_bound_3, hs⟩ := evaluation_difference_bound_main_implication_chain_2 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, final_assembly_result, h_key_result, hmN⟩ := parameter_inequality_chain_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_size_bound_3
  intro J left_kernel_of_one_minus_eps M hM h_main_2
  have hJ1 : ((base_growth_function a (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have m_le_threshold : bounded_height_framework.negation_vector M ≤ ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_main_2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ := from_growth_bounds_diophantine_3 ⟨hT, hτ, final_assembly_result, h_key_result, h_second_component, hsN, hmN⟩ j_squared_eq_neg_one
    (from_growth_bounds_diophantine_2 hL ⟨hT, hτ, final_assembly_result, h_key_result, h_second_component, hsN, hmN⟩ hn hJ1) M hM m_le_threshold
  have h_pos : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, hR⟩ := hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_6, hkp, h_last_component_8⟩ :=
    sigma_cubed_parameter_bounds_consequence T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_size_bound_3 hsN h_last_obtained hpq_result
  refine ⟨p, hp, s.N * σ, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, fun y' hy' => ?_⟩
  obtain ⟨h_last_bound, h_hs_result⟩ := hs p W ζ σ E y' h_poly_comb_prop hU h_last_component_8 hpq_result
  have h_intro_48 := hR y' hy'
  have factorial_smul_divided_power := bounded_rule_values_proof T _ J q y e hT h_pos hV
  intro r hr
  obtain ⟨hS, hK, h_node_count_bound, h_diag_bound, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_coeff_eq_8 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_8.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_8.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨valuation_compat_2, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_bound_4 := error_term_decay_inequality_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_last_bound valuation_compat_2 hC h_diag_bound h_assumption_2
  have h_ratio_pos : 0 < G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.rel_distance_mod_p_transference_main_2 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have ht := approximation_transfer_3.approximate_sum_ratio_bound_instance r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S f.P)
    (fun f => bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.rel_distance_mod_p_transference_main_2 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => ⟨h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.1 (by have := (intertwining_structured_decomposition_partition_3 f hf).2.2.2.1; rw [h_node_count_bound_3]; omega),
      h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.2.2 (by rw [h_node_count_bound_3]; show 1 + 1 ≤ _; omega)⟩)
    (h_intro_48 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

end bounded_height_framework.eventually_rat_approximation_pow4
