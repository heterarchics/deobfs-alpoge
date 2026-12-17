import Proofs.diophantine_complexity_bounds_2
import Proofs.diophantine_growth_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial E E.scale_params
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

open pair_correlation_complexity in
theorem main_approximation_existence_diophantine_complexity_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n b k : ℕ) (kernel_nonzero : Nonempty ι)
    (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι * n ≤ b) (hk : 1 ≤ k) :
    ∃ s : module_map_teichmuller.scale_params, s.A ≤ complexity_bound_pair_correlation_complexity b n k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ complexity_bound_pair_correlation_complexity b n k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (E : G.is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) → probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) → complexity_bound_pair_correlation_complexity b n k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ complexity_bound_pair_correlation_complexity b n k * G.rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ x x' : module_map_teichmuller.boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
        x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → expression_node_count x + expression_node_count x' ≤ k →
        |valued_lattice.rel (G.eval_mod_p s ζ E σ y x) (G.eval_mod_p s ζ E σ y x') - G.rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y x x'| ≤
          1 / k * G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
  have h_kernel_bound : pair_correlation_estimate_exists := main_theorem_pair_correlation_estimate hypothesis_a_volume_growth_bound main_result_hypothesis_b volume_growth_bound_implies_counting_volume_sandwich volume_growth_bound_implies_volume_approximation_existence volume_growth_bound_implies_shifted_volume_bound shifted_volume_bound_implies_solution_count_bound counting_sandwich_implies_uniform_error volume_approx_implies_lattice_index_error implication_chain_to_main_density theorem_E_main theorem_E_secondary instance_pair_correlation_complexity
  have hnum : quantity_comparison_property := main_result_2 epsilon_bound_polynomial_property
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := kernel_nonzero
    exact le_trans (not_indep_x l).1 (not_indep_x l).2
  haveI : Nonempty (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    obtain ⟨l⟩ := kernel_nonzero
    exact ⟨⟨(l, 0), (not_indep_x l).1⟩⟩
  have hb1 : 1 ≤ count_in_set dep := Fintype.card_pos
  have h_dim_bound : count_in_set dep ≤ b := by
    have h := Fintype.card_le_of_injective
      (fun β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (not_indep_x β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans hι
  have add_order_eq_n : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨hε0, epsilon_minus_one_mem, epsilon_bound_poly, h_eps_mul_le⟩ := epsilon_bound_polynomial_property.2 (count_in_set dep) k hk
  obtain ⟨valuation_compat_2, -⟩ := epsilon_bound_polynomial_property.1 (count_in_set dep) hb1
  obtain ⟨-, hN, hAF, h_boolean_weight, sigma_2⟩ := hnum (count_in_set dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) := (hnum (count_in_set dep) n k hb1 hn1 hk).1
  obtain ⟨hA, boolean_component_weight, par⟩ := trivial_parameter_existence_with_volume (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep) n
    (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 epsilon_bound_poly hn1 add_order_eq_n
  have core := main_proposition_statement_holds G.transference_principle_main dep n k kernel_nonzero not_indep_x hk (max_bound_times_six (count_in_set dep)) (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 valuation_compat_2 (h_kernel_bound dep) epsilon_minus_one_mem epsilon_bound_poly h_eps_mul_le
    (sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (threshold_max_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (epsilon_factor (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) hA boolean_component_weight par
  have hmono : (complexity_bound_pair_correlation_complexity (count_in_set dep) n k : ℝ) ≤ complexity_bound_pair_correlation_complexity b n k := by
    exact_mod_cast monotonicity_complexity_bound _ _ _ _ _ _ h_dim_bound le_rfl le_rfl
  refine ⟨⟨sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k), epsilon_bound_pair_correlation_complexity (count_in_set dep) k, hA, hε0⟩, hAF.trans hmono, epsilon_minus_one_mem, ?_, ?_, ?_⟩
  · show epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (complexity_bound_pair_correlation_complexity b n k : ℝ) * (epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (sigma_2.trans hmono).trans hσ
    obtain ⟨hl, h_complex_sign⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_complex_sign⟩
    calc (1 : ℝ) ≤ complexity_bound_pair_correlation_complexity (count_in_set dep) n k * (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) / 2) := h_boolean_weight
      _ ≤ complexity_bound_pair_correlation_complexity b n k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

open local_field_graph_evaluation in
theorem implies_bounded_complexity_main : main_implication_five_arg := by
  intro hL T b hT hτ hι
  have hk : 1 ≤ T.k := hT.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := (parameter_inequality_chain_local_field_graph_evaluation_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_second_component, hsN, h_size_bound_3, hs⟩ := main_approximation_existence_diophantine_complexity_bounds T.dep T.n b (20 * T.k ^ 4) hT.ne hT.dep hι (by omega)
  obtain ⟨-, final_assembly_result, h_key_result, hmN⟩ := parameter_inequality_chain_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_size_bound_3
  intro J left_kernel_of_one_minus_eps M hM h_main_2
  have hJ1 : ((eventually_rat_approximation_pow4.base_growth_function T.n (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have m_le_threshold : bounded_height_framework.negation_vector M ≤ ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_main_2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ := eventually_rat_approximation_pow4.from_growth_bounds_diophantine_3 ⟨hT, hτ, final_assembly_result, h_key_result, h_second_component, hsN, hmN⟩ j_squared_eq_neg_one
    (eventually_rat_approximation_pow4.from_growth_bounds_diophantine_2 hL ⟨hT, hτ, final_assembly_result, h_key_result, h_second_component, hsN, hmN⟩ le_rfl hJ1) M hM m_le_threshold
  have h_pos : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, hR⟩ := hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_6, hkp, h_last_component_8⟩ :=
    sigma_cubed_parameter_bounds_consequence T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) p s.N σ hk rfl h_size_bound_3 hsN h_last_obtained hpq_result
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
  have h_sum_bound_4 := error_term_decay_inequality_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4)) _ r.γ _ hk rfl h_last_bound valuation_compat_2 hC h_diag_bound h_assumption_2
  have h_ratio_pos : 0 < G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4) : ℝ) * G.rel_distance_mod_p_transference_main_2 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have ht := approximation_transfer_3.approximate_sum_ratio_bound_instance r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S f.P)
    (fun f => bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (bounded_height_framework.height_data_distance p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.rel_distance_mod_p_transference_main_2 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b T.n (20 * T.k ^ 4) : ℕ) : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => ⟨h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.1 (by have := (intertwining_structured_decomposition_partition_3 f hf).2.2.2.1; rw [h_node_count_bound_3]; omega),
      h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.2.2 (by rw [h_node_count_bound_3]; show 1 + 1 ≤ _; omega)⟩)
    (h_intro_48 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

end bounded_height_framework.adelic_transcendence_setup
