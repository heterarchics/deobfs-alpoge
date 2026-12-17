import Proofs.bounded_complexity_implies
import Proofs.lattice_counting_bounds
import Proofs.bounded_estimate_predicate

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField bounded_height_framework_2.E bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem tower_exponent_bound_result (sieve_main_bounds_2 : bounded_estimate_prop) {n a : ℕ} (hna : n ≤ a) :
    single_type_ramsey_bound (tower_exponent_bound_main_estimates_and_descent n) n a (auxiliary_bound_n_a_k n a) := by
  rintro F _ _ T J h_w_le_truncation h1 hτ rfl hι left_kernel_of_one_minus_eps
  have hk : 1 ≤ T.k := h_w_le_truncation.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := (parameter_inequality_chain_local_field_graph_evaluation_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_second_component_5, hsN, h_size_bound_5, hs⟩ := existence_of_approximate_lattice_counting T.dep T.n a (20 * T.k ^ 4) h_w_le_truncation.ne h_w_le_truncation.dep hι hna (by omega)
  obtain ⟨-, final_assembly_result, h_key_result, hmN⟩ :=
    parameter_inequality_chain_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_size_bound_5
  have hH : valid_induction_hypothesis T s (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) := ⟨h_w_le_truncation, hτ, final_assembly_result, h_key_result, h_second_component_5, hsN, hmN⟩
  intro M hM h_main_4
  have j_squared_eq_neg_one : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have transition_matrix_existence : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg transition_matrix_existence h
    linarith [norm_nonneg_number_field_main_result M]
  have m_le_threshold : mean_log_abs_norm M ≤ ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, norm_inv_two_rat_le_one, hy⟩ := sieve_main_bounds_2 F T s (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) J hH h1 left_kernel_of_one_minus_eps M hM m_le_threshold
  have h_pos_2 : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, h_extra_47, h_intro_101, hU, h_extra_hypothesis_5, h_last_obtained_2, hpq_result, hR⟩ :=
    hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_6, hkp, h_last_component_40⟩ :=
    sigma_cubed_parameter_bounds_consequence T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_size_bound_5 hsN h_last_obtained_2 hpq_result
  refine ⟨p, hp, iterated_frobenius_comp p T.n τ, s.N * σ, hpq, unit_preserved_under_iterated_frobenius h_extra_47, hkp, transition_bound, h_scaled_bound_6, fun y' hy' => ?_⟩
  have frobenius_power_eq : ∀ v l', (q : witt_vector_over_Zp p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => frobenius_power_shift_identity (h_w_le_truncation.dep l').1 (h_w_le_truncation.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have log_height_nonneg_5 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := frobenius_power_eq T.o l'
    rw [hV.zero, hV.small T.o h_w_le_truncation.zero] at h
    simpa using h
  have h_energy_bound := energy_bound L hH (rule_output_bounded_by_J hτ h_pos_2 hV) ξ Z w σ _ log_height_nonneg_5 (hR _ frobenius_power_eq)
  obtain ⟨h_last_bound_2, h_hs_result⟩ := hs p W ζ ξ σ l Z w y' h_intro_101 hU h_extra_hypothesis_5 h_last_component_40 hpq_result
  intro r hr
  obtain ⟨hS, hK, h_node_count_bound, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T h_w_le_truncation (20 * T.k ^ 4) (by omega) r hr
  have factorial_smul_divided_power := rule_output_bounded_by_J hτ h_pos_2 hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ mean_log_abs_norm (y r.z f.ϖ) / J * f.g ∧ mean_log_abs_norm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_coeff_eq_13 := factorial_smul_divided_power f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_13.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_13.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨valuation_compat_3, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => mean_log_abs_norm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_bound_4 := error_term_decay_inequality_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_last_bound_2 valuation_compat_3 hC h_diag_bound_2 h_assumption_2
  have h_ratio_pos : 0 < relative_ratio ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℝ) * relative_ratio ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have ht := approximation_transfer_3.approximate_sum_ratio_bound_instance r.pl (fun f => mean_log_abs_norm (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S) (eval_step_composition ξ Z w σ s _ f.P))
    (fun f => valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S) (eval_step_composition ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalized_eval_ratio p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalized_eval_ratio p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S) (eval_step_composition ξ Z w σ s _ (r.K T.o)))
    (normalized_eval_ratio p T.dep (s.N * σ) y' r.S (r.K T.o)) (relative_ratio ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => ⟨h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.1 (by have := (intertwining_structured_decomposition_partition_3 f hf).2.2.2.1; rw [h_node_count_bound_3]; omega),
      h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.2.2 (by rw [h_node_count_bound_3]; show 1 + 1 ≤ _; omega)⟩)
    (h_energy_bound r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

end bounded_height_framework_2.algebraic_number_theory_minkowski.paired_orthogonality
