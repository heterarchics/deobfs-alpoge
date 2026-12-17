import Proofs.bounded_height_conjecture
import Proofs.equidistribution_diagonal_bound
import Proofs.tau_upper_bound_trivial
import Proofs.witt_vector_approximation_8
import Proofs.p_adic_approximation_2
import Proofs.polynomial_resultant_bounds
import Proofs.trivial_opaque_instance
import Proofs.bounded_presentation_base

namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
def auxiliary_bound_definition (a k : ℕ) : ℕ := def_Q_bound a (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * k ^ 4))
def derived_bound_definition (k : ℕ) : ℕ := (auxiliary_bound_definition (5 * k ^ 2) (hilbert_nullstellensatz_core.tower_height k) + 1) * hilbert_nullstellensatz_core.tower_height k
end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

open pair_correlation_complexity in
theorem existence_of_approximate_lattice_counting {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (kernel_nonzero : Nonempty ι)
    (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth, s.A ≤ complexity_bound_pair_correlation_complexity (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ complexity_bound_pair_correlation_complexity (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (E : G.dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) → probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω) → complexity_bound_pair_correlation_complexity (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ complexity_bound_pair_correlation_complexity (a ^ 2) a k * G.rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ x x' : module_map_teichmuller.galois_setting (move_type ι V), x.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) →
        x'.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) → expression_node_count x + expression_node_count x' ≤ k →
        |valued_lattice.rel (G.eval_mod_p s ζ E σ y x) (G.eval_mod_p s ζ E σ y x') - G.rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y x x'| ≤
          1 / k * G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
  have h_kernel_bound : pair_correlation_estimate_exists := main_theorem_pair_correlation_estimate hypothesis_a_volume_growth_bound main_result_hypothesis_b volume_growth_bound_implies_counting_volume_sandwich volume_growth_bound_implies_volume_approximation_existence volume_growth_bound_implies_shifted_volume_bound shifted_volume_bound_implies_solution_count_bound counting_sandwich_implies_uniform_error volume_approx_implies_lattice_index_error implication_chain_to_main_density theorem_E_main theorem_E_secondary instance_pair_correlation_complexity
  have hnum : quantity_comparison_property := main_result_7 epsilon_bound_polynomial_property
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := kernel_nonzero
    exact le_trans (not_indep_x l).1 (not_indep_x l).2
  haveI : Nonempty (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    obtain ⟨l⟩ := kernel_nonzero
    exact ⟨⟨(l, 0), (not_indep_x l).1⟩⟩
  have hb1 : 1 ≤ count_in_set dep := Fintype.card_pos
  have h_dim_bound : count_in_set dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (not_indep_x β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc count_in_set dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have add_order_eq_n_2 : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨hε0, epsilon_minus_one_mem, epsilon_bound_poly, h_eps_mul_le⟩ := epsilon_bound_polynomial_property.2 (count_in_set dep) k hk
  obtain ⟨valuation_compat_3, -⟩ := epsilon_bound_polynomial_property.1 (count_in_set dep) hb1
  obtain ⟨-, hN, hAF, h_boolean_weight, sigma_2⟩ := hnum (count_in_set dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) := (hnum (count_in_set dep) n k hb1 hn1 hk).1
  obtain ⟨hA, ratio_le_sum_cross, par⟩ := trivial_parameter_existence_with_volume (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep) n
    (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 epsilon_bound_poly hn1 add_order_eq_n_2
  have core := main_proposition_statement_holds G.transference_principle_main dep n k kernel_nonzero not_indep_x hk (max_bound_times_six (count_in_set dep)) (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 valuation_compat_3 (h_kernel_bound dep) epsilon_minus_one_mem epsilon_bound_poly h_eps_mul_le
    (sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (threshold_max_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (epsilon_factor (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) hA ratio_le_sum_cross par
  have hmono : (complexity_bound_pair_correlation_complexity (count_in_set dep) n k : ℝ) ≤ complexity_bound_pair_correlation_complexity (a ^ 2) a k := by
    exact_mod_cast monotonicity_complexity_bound _ _ _ _ _ _ h_dim_bound hn le_rfl
  refine ⟨⟨sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k), epsilon_bound_pair_correlation_complexity (count_in_set dep) k, hA, hε0⟩, hAF.trans hmono, epsilon_minus_one_mem, ?_, ?_, ?_⟩
  · show epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (complexity_bound_pair_correlation_complexity (a ^ 2) a k : ℝ) * (epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (sigma_2.trans hmono).trans hσ
    obtain ⟨hl, h_complex_sign⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_complex_sign⟩
    calc (1 : ℝ) ≤ complexity_bound_pair_correlation_complexity (count_in_set dep) n k * (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) / 2) := h_boolean_weight
      _ ≤ complexity_bound_pair_correlation_complexity (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

theorem expanded_bound_monotone_in_n (M : ℕ) {n n' : ℕ} (h : n ≤ n') : expanded_bound M n ≤ expanded_bound M n' := by
  unfold expanded_bound composite_bound_approximation_framework coefficient_sum_norm power_of_two_bound_approximation_framework threshold_max_approximation_framework
  gcongr <;> norm_num

open local_field_graph_evaluation in
theorem prime_factorization_property_from_bound (st : birational_geometry_bundle_valuation_extension_main_theorems) {T : problem_data} {s : module_map_teichmuller.ultrafilter_limit_structure_reduction_valuation_roth} {m a : ℕ} {J : ℝ} (hH : valid_induction_hypothesis T s m)
    (hn : T.n ≤ a) (left_kernel_of_one_minus_eps : (def_Q_bound a m : ℝ) ≤ J) : prime_factorization_property_approximation_framework T s m (def_Q_bound a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (parameter_size_bounds hH).2.2.1
  have nat_index_eq : 1 ≤ expanded_bound 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold expanded_bound; omega)
  have mono : def_Q_bound T.n m ≤ def_Q_bound a m :=
    Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (expanded_bound_monotone_in_n 2000 hn) 2))
  have hF : main_sieve_existence_local_field_graph_evaluation T s m (def_Q_bound a m) J := via_Q_bound G.base_case_theorem_holds trivial_opaque_structure_instance st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) left_kernel_of_one_minus_eps)
  have intro_var := approximation_transfer_3.psi_implies_io_instance approximation_transfer_3.psi_lower_bound_instance
  have operator_sum_decomp := main_result_109 intro_var m_bound_membership_result up_atom_preserves_bound_result up_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds
  have hPl := instance_local_field_graph_evaluation intro_var operator_sum_decomp up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance rule_rank_bound_instance approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have hR : aggregated_rule_error_bound := main_bound_chain_three hPl approximation_transfer_3.psi_lower_bound_instance up_preserves_bound_result up_atom_preserves_bound_result weight_growth_bound_instance approximation_transfer_3.up_eval_leq_M_eval_graph_evaluation_list_bounds approximation_transfer_3.M_eval_leq_single_graph_evaluation_list_bounds rule_rank_bound_instance
    approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds approximation_transfer_3.rule_conclusion_evaluation_bound
  have h_matrix_eq : rel_approximation_bound := approximation_transfer_3.trivial_conclusion_from_main_hypotheses eval_agrees_mod_pn_local_field_graph_evaluation_3 trivial_opaque_structure_instance.feasible_set_def lattice_val_relative_continuity
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) left_kernel_of_one_minus_eps
  have hT := hH.wf
  intro M hM h_main_4
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hq_mem⟩ := hF M hM h_main_4
  have h_pos_2 : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hq_mem y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, h_main_bound_3⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, fun y' hy' => ?_⟩
  have h0 := lift_preserves_vanishing_mod_pn T _ J q y e p y' hT hV hy'
  have hrd := h_matrix_eq T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_main_bound_3 y' hy')
  have factorial_smul_divided_power := bounded_rule_values_proof T _ J q y e hT h_pos_2 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_sum_filter := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_coeff_eq_13 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_13.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_13.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨valuation_compat_3, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hrd r hr
  have ht := weighted_sum_perturbation_bound_holds r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_inv_two_real_le_one h_sum_filter
  have he := numeric_error_bound_inequality_holds T.k m _ r.γ s.N hk hH.k hH.nilpotent_part_in_domain valuation_compat_3 hC h_diag_bound_2 h_assumption_2
  exact ht.trans (add_le_add le_rfl he)

open local_field_graph_evaluation in
theorem prime_extraction_property_instance (st : birational_geometry_bundle_valuation_extension_main_theorems) {T : problem_data} {a : ℕ} (hT : T.problem_valid) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : prime_extraction_property_approximation_framework T (auxiliary_bound_definition a T.k) (auxiliary_bound_definition a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have tk_plus_one_le : T.k + 1 ≤ 20 * T.k ^ 4 := (parameter_inequality_chain_local_field_graph_evaluation_2 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_second_component_5, hsN, h_size_bound_5, hs⟩ := existence_of_approximate_lattice_counting T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, final_assembly_result, h_key_result, hmN⟩ := parameter_inequality_chain_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_size_bound_5
  intro J left_kernel_of_one_minus_eps M hM h_main_4
  have hJ1 : ((def_Q_bound a (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have m_le_threshold : bounded_height_framework_2.iterate_F_R M ≤ ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast final_assembly_result) j_squared_eq_neg_one)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ := prime_factorization_property_from_bound st ⟨hT, hτ, final_assembly_result, h_key_result, h_second_component_5, hsN, hmN⟩ hn hJ1 M hM m_le_threshold
  have h_pos_2 : 0 < J := prime_bound_implies_positive_proof q J hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained_2, hpq_result, hR⟩ := hy y e hV
  obtain ⟨transition_bound, h_scaled_bound_6, hkp, h_last_component_40⟩ :=
    sigma_cubed_parameter_bounds_consequence T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_size_bound_5 hsN h_last_obtained_2 hpq_result
  refine ⟨p, hp, s.N * σ, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, fun y' hy' => ?_⟩
  obtain ⟨h_last_bound_2, h_hs_result⟩ := hs p W ζ σ E y' h_poly_comb_prop hU h_last_component_40 hpq_result
  have h_intro_128 := hR y' hy'
  have factorial_smul_divided_power := bounded_rule_values_proof T _ J q y e hT h_pos_2 hV
  intro r hr
  obtain ⟨hS, hK, h_node_count_bound, h_diag_bound_2, h_assumption_2, hlen, intertwining_structured_decomposition_partition_3⟩ := approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_coeff_eq_13 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_13.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_13.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨valuation_compat_3, hC⟩ := bounded_list_sum_range_proved r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_bound_4 := error_term_decay_inequality_local_field_graph_evaluation_2 T.k (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_last_bound_2 valuation_compat_3 hC h_diag_bound_2 h_assumption_2
  have h_ratio_pos : 0 < G.rel_distance_mod_p_transference_main_2 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.rel_distance_mod_p_transference_main_2 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_node_count_bound_3 : expression_node_count r.S = 1 := rfl
  have ht := approximation_transfer_3.approximate_sum_ratio_bound_instance r.pl (fun f => bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S f.P)
    (fun f => bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o)))
    (bounded_height_framework_2.height_data_distance p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.rel_distance_mod_p_transference_main_2 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_ratio_pos (by positivity) (fun f hf => (hc f hf).1)
    (h_hs_result _ _ hS hK (by rw [h_node_count_bound_3]; omega))
    (fun f hf => ⟨h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.1 (by have := (intertwining_structured_decomposition_partition_3 f hf).2.2.2.1; rw [h_node_count_bound_3]; omega),
      h_hs_result _ _ hS (intertwining_structured_decomposition_partition_3 f hf).2.2.2.2 (by rw [h_node_count_bound_3]; show 1 + 1 ≤ _; omega)⟩)
    (h_intro_128 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_bound_4)

open hilbert_nullstellensatz_core diophantine_approximation_main_2 in
theorem derived_bound_satisfies_polynomial_property (st : birational_geometry_bundle_valuation_extension_main_theorems) : function_satisfies_polynomial_property derived_bound_definition := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M left_kernel_of_one_minus_eps hτ intertwining_structured_decomposition_partition_3 hM h_main_4
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := opaque_hypothesis_implies_opaque_conclusion_hilbert_nullstellensatz_core parameter_growth_conditions_hold ι κ φ n s k hι hκ hφ hn hnk hs
  have h_size_ge_one : 1 ≤ tower_height k := le_trans from_membership hk.le
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι φ s k hι hφ from_membership hs g τ γ (fun j f => iterate_F_R (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le, by
      rw [div_le_iff₀ h_pos_2]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : iterate_F_R M ≤ ((main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  have j_squared_eq_neg_one : ((auxiliary_bound_definition (5 * k ^ 2) (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    exact_mod_cast (show auxiliary_bound_definition (5 * k ^ 2) (tower_height k) ≤ derived_bound_definition k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one))
  have card : Fintype.card (compatible_norm_map_structure ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := prime_extraction_property_instance st (hwf x) (tau_upper_bound_trivial ι κ φ n s k x from_membership) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, term_grabup⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (main_approximation_implication_witt_vector_weight_filtration polynomial_evaluation_bound_instance parameter_growth_conditions_hold ι κ φ n s k hι hκ hφ hn hnk hs (auxiliary_bound_definition (5 * k ^ 2) (tower_height k)) J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_division_bound⟩ := opaque_p_adic_approximation_property ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_representation hz
  exact combined_framework_conclusion_holds computable_add_self dimension_ratio_bound_public congruence_monotonicity_bound_holds ad_action_orthogonality (framework_implication_chain_holds_transcendence_size_parameter congruence_monotonicity_bound_holds parameter_growth_conditions_hold product_in_ideal_class_holds evaluation_membership_bounds_hilbert_nullstellensatz_core_2 monomial_case_bound_proved atom_power_case_bound_main linear_combination_remainder_ideal_bound) weight_bound_via_dp_holds parameter_growth_conditions_hold ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (x_var_high (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => iterate_F_R (eval_integer_coefficient (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => iterate_F_R (w i f) / J)
    (fun c => ⟨(hρ c).1.1, log_height_division_bound c⟩) (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_6
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (term_grabup _ hrep) hA

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
