import Proofs.pair_correlation_complexity

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.pair_correlation_complexity
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)

theorem main_theorem_pair_correlation_estimate (h1 : hypothesis_a_is_volume_growth_bound) (h2 : hypothesis_b_is_existence_of_solution) (h3 : implication_volume_growth_to_counting_sandwich) (h4 : implication_volume_growth_to_approximation_existence) (h5 : implication_volume_growth_to_shifted_volume_bound) (reduction_coordinate_height_dichotomy : implication_shifted_volume_to_solution_count_bound)
    (h7 : implication_counting_sandwich_to_uniform_error) (z_sub_x_ne_zero : implication_approximation_to_lattice_index_error) (h_sub_ne_zero : implication_chain_to_main_1) (eval_sum_result : implication_chain_to_main_2) (hd_one_one : condition_a_implies_main_density) (h12 : condition_b_implies_main_bound) : pair_correlation_estimate_exists := by
  have family_restrict_to_inl : volume_growth_bound := h1
  have mv_poly_add_coeff : counting_volume_sandwich := h3 family_restrict_to_inl
  have cl : volume_approximation_existence := h4 family_restrict_to_inl
  have la : shifted_volume_bound := h5 family_restrict_to_inl
  have cn : solution_count_bound := reduction_coordinate_height_dichotomy la
  have tot : uniform_counting_error := h7 mv_poly_add_coeff
  have h_tot : uniform_lattice_index_error := z_sub_x_ne_zero cl
  have sub_with_lift : main_density_estimate_pair_correlation_complexity := h_sub_ne_zero tot h_tot
  have lt : main_bound_with_z_theta := eval_sum_result sub_with_lift la cn
  have lc : main_bound_with_weights := hd_one_one sub_with_lift tot cn
  have gen : existence_of_solution_pair_correlation_complexity := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @sub_with_lift @tot dep

theorem extended_main_theorem_monotone_computable_function (h0 : G.transference_struct) (h1 : hypothesis_a_is_volume_growth_bound) (h2 : hypothesis_b_is_existence_of_solution) (h3 : implication_volume_growth_to_counting_sandwich) (h4 : implication_volume_growth_to_approximation_existence) (h5 : implication_volume_growth_to_shifted_volume_bound) (reduction_coordinate_height_dichotomy : implication_shifted_volume_to_solution_count_bound)
    (h7 : implication_counting_sandwich_to_uniform_error) (z_sub_x_ne_zero : implication_approximation_to_lattice_index_error) (h_sub_ne_zero : implication_chain_to_main_1) (eval_sum_result : implication_chain_to_main_2) (hd_one_one : condition_a_implies_main_density) (h12 : condition_b_implies_main_bound) (h13 : parameter_existence_with_volume)
    (one_minus_s_sq : main_proposition_statement) (h_pow_le_3 : epsilon_bound_property) (pow_k_eq_16 : epsilon_implies_comparison) (apply_bound_lemma : monotonicity_of_pair_correlation_complexity) (one_le_pow_eighteen : computability_of_diagonal_complexity) : bounded_height_framework_2.E.exists_monotone_computable_function_with_property := by
  have h_kernel_bound : pair_correlation_estimate_exists := main_theorem_pair_correlation_estimate h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12
  have hnum : quantity_comparison_property := pow_k_eq_16 h_pow_le_3
  refine ⟨diagonal_complexity, one_le_pow_eighteen, fun a c hac => apply_bound_lemma _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k kernel_nonzero not_indep_x hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 kernel_nonzero) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := kernel_nonzero
    exact le_trans (not_indep_x l).1 (not_indep_x l).2
  haveI : Nonempty (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    obtain ⟨l⟩ := kernel_nonzero
    exact ⟨⟨(l, 0), (not_indep_x l).1⟩⟩
  have hb1 : 1 ≤ count_in_set dep := Fintype.card_pos
  have h_dim_bound : count_in_set dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (not_indep_x β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc count_in_set dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have add_order_eq_n_2 : ∀ β : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨hε0, epsilon_minus_one_mem, epsilon_bound_poly, h_eps_mul_le⟩ := h_pow_le_3.2 (count_in_set dep) k hk
  obtain ⟨valuation_compat_3, -⟩ := h_pow_le_3.1 (count_in_set dep) hb1
  obtain ⟨-, hN, hAF, h_boolean_weight, sigma_2⟩ := hnum (count_in_set dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) := (hnum (count_in_set dep) n k hb1 hn1 hk).1
  obtain ⟨hA, ratio_le_sum_cross, par⟩ := h13 (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (module_map_teichmuller.unitary_approximation_setup.alg_hom_rename dep) n
    (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 epsilon_bound_poly hn1 add_order_eq_n_2
  have core := one_minus_s_sq h0 dep n k kernel_nonzero not_indep_x hk (max_bound_times_six (count_in_set dep)) (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) hε0 valuation_compat_3 (h_kernel_bound dep) epsilon_minus_one_mem epsilon_bound_poly h_eps_mul_le
    (sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (threshold_max_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) (epsilon_factor (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k)) hA ratio_le_sum_cross par
  have hmono : (complexity_bound_pair_correlation_complexity (count_in_set dep) n k : ℝ) ≤ diagonal_complexity k := by
    exact_mod_cast apply_bound_lemma _ _ _ _ _ _ h_dim_bound hn le_rfl
  refine ⟨⟨sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k), epsilon_bound_pair_correlation_complexity (count_in_set dep) k, hA, hε0⟩, hAF.trans hmono, epsilon_minus_one_mem, ?_, ?_, ?_⟩
  · show epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (diagonal_complexity k : ℝ) * (epsilon_bound_pair_correlation_complexity (count_in_set dep) k / sigma_bound (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (sigma_2.trans hmono).trans hσ
    obtain ⟨hl, h_complex_sign⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_complex_sign⟩
    calc (1 : ℝ) ≤ complexity_bound_pair_correlation_complexity (count_in_set dep) n k * (scaled_product_pair_correlation_complexity (count_in_set dep) n (epsilon_bound_pair_correlation_complexity (count_in_set dep) k) / 2) := h_boolean_weight
      _ ≤ diagonal_complexity k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end bounded_height_framework_2.E.pair_correlation_complexity
