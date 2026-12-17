import Proofs.lattice_energy_bound
import Proofs.witt_frobenius_iteration
import Proofs.norm_output_bound
import Proofs.local_field_param_bounds
import Proofs.approximate_sum_ratio

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant bounded_height_framework.E bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem implies_bounded_complexity_holds : main_implication_five_arg := by
  intro D P hD hP F _ _ T J h_w_le_truncation pos_log_bound hτ left_kernel_of_one_minus_eps
  have hk : 1 ≤ T.k := h_w_le_truncation.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, h_second_component_4, hsN, h_size_bound_7, hs⟩ := hD T.dep T.n k' h_w_le_truncation.ne h_w_le_truncation.dep
    (by have := h_w_le_truncation.card.1; omega) (by have := h_w_le_truncation.card.2.1; omega)
  obtain ⟨-, final_assembly_result, h_key_result_3, hmN⟩ := parameter_inequality_chain_local_field_graph_evaluation_2 T.k (D k') m s.A s.N hk rfl hsA hsN h_size_bound_7
  have hH : lie_submodule_congruence_data T s m := ⟨h_w_le_truncation, hτ, final_assembly_result, h_key_result_3, h_second_component_4, hsN, hmN⟩
  intro M hM h_main_3
  have j_squared_eq_neg_one : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((norm_nonneg_number_field_main_result M).trans h_main_3) (by exact_mod_cast hk)
  have m_le_threshold : local_height_weight M ≤ (m : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, norm_inv_two_rat_le_one, hy⟩ := hP F T s m J hH pos_log_bound left_kernel_of_one_minus_eps M hM m_le_threshold
  have h_pos_2 : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, h_extra_32, h_intro_83, hU, h_extra_hypothesis_5, h_last_obtained_2, hpq_result,
    hR⟩ := hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_9, hkp, sigma_cubed_bound⟩ := sigma_cubed_parameter_bounds_consequence T.k (D k') m p s.N σ hk rfl h_size_bound_7 hsN h_last_obtained_2 hpq_result
  refine ⟨p, hp, iterated_frobenius_comp p T.n τ, s.N * σ, hpq, unit_preserved_under_iterated_frobenius h_extra_32, hkp, transition_bound, h_scaled_bound_9,
    fun y' hy' => ?_⟩
  have frobenius_power_eq : ∀ v l', (q : witt_vector_over_Zp p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    frobenius_power_shift_identity (h_w_le_truncation.dep l').1 (h_w_le_truncation.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have log_height_nonneg_2 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := frobenius_power_eq T.o l'
    rw [hV.zero, hV.small T.o h_w_le_truncation.zero] at h
    simpa using h
  have h_key_3 := rule_output_bounded_by_J hτ h_pos_2 hV
  have h_energy_bound := energy_bound L hH h_key_3 ξ Z w σ _ log_height_nonneg_2 (hR _ frobenius_power_eq)
  obtain ⟨h_last_bound_4, h_hs_result⟩ := hs p W ζ ξ σ l Z w y' h_intro_83 hU h_extra_hypothesis_5 sigma_cubed_bound hpq_result
  have h_ratio_pos : 0 < relative_ratio ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h_last_bound_4) (Nat.cast_nonneg _)
  have hatom : ∀ a : move_type T.ι T.V, expression_node_count (boolean_formula.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, h_node_count_bound, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := polynomial_function_family.rule_evaluation_bound_graph_evaluation_list_bounds T h_w_le_truncation k' (by omega) r hr
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ local_height_weight (y r.z f.ϖ) / J * f.g ∧
      local_height_weight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨moller_character_formula, moller_column_decomposition⟩ := h_key_3 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := intertwining_structured_decomposition_partition_3 f hf
    have k_at_least_three : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg moller_character_formula hg0,
      ((mul_le_mul moller_column_decomposition hgk hg0 zero_le_one).trans_eq (one_mul _)).trans k_at_least_three⟩
  obtain ⟨valuation_compat_2, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => local_height_weight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have h_sum_bound_4 := error_term_decay_inequality_local_field_graph_evaluation_2 T.k (D k') m _ r.γ _ hk rfl h_last_bound_4 valuation_compat_2 hC h_diag_bound_2 h_assumption_2
  have ht := polynomial_function_family.approximate_sum_ratio_bound_instance r.pl (fun f => local_height_weight (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S) (eval_step_composition ξ Z w σ s _ f.P))
    (fun f => valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S)
      (eval_step_composition ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => normalized_eval_ratio p T.dep (s.N * σ) y' r.S f.P)
    (fun f => normalized_eval_ratio p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (eval_step_composition ξ Z w σ s _ r.S) (eval_step_composition ξ Z w σ s _ (r.K T.o)))
    (normalized_eval_ratio p T.dep (s.N * σ) y' r.S (r.K T.o)) (relative_ratio ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => by
      obtain ⟨-, -, result_x, node_count_bound_2, third_component_6⟩ := intertwining_structured_decomposition_partition_3 f hf
      exact ⟨h_hs_result _ _ hS result_x (by rw [h_node_count_bound_3]; omega),
        h_hs_result _ _ hS third_component_6 (by rw [h_node_count_bound_3, hatom]; omega)⟩)
    (h_energy_bound r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

end bounded_height_framework.algebraic_number_theory_minkowski
