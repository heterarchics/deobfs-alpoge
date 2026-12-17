import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

variable {A : adelic_structure} {q : Nat.Primes}

private theorem scaling_lipschitz_bound_main_implication_chain_2_3 (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ((A.pl q).scale_selection ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl q).sub_unit_has_trivial_valuation y y') (Nat.cast_nonneg m)

private theorem group_action_scaling_bound (g : exists_renaming_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).scale_selection ((m : ℝ≥0) • y)) ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).scale_selection ((m : ℝ≥0) • y) = (A.pl q).scale_selection ((m : ℝ≥0) • (g • y)) :=
    (adelic_structure.embed_equivariant (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).scale_selection y)).1.symm.trans
      (congrArg (A.pl q).scale_selection (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g (m : ℝ≥0) y))
  rw [h]
  exact scaling_lipschitz_bound_main_implication_chain_2_3 m (g • y) y

theorem implication_g_holds_unconditionally : implication_g_prop := by
  intro trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have h_intro_var_41 := filtration_from_base K dep τ hK hS
  have h_weight_bound_6 := weight_bound_from_filtration K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have h_det_norm_lower_bound : ∀ α, K.growth_rate_param ≤ S_bound K dep α := fun α => (h_intro_var_41.size α).2
  have weighted_monomial_function : good_tuple_structure_truncated_gauge_approximation K.S R.Z (10 * K.π) 0 :=
    (prop_a_implies_approximation K hK R.Z R.Z (S_bound K dep) 1 R.indexed_family_indep h_det_norm_lower_bound h_intro_var_41.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := local_bound_propagation K dep τ hK hS q R.Z ((A.pl q).scale_selection ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) hloc (div_nonneg hK.normalized_squared_norm.1.le (hK.q_pow_pos 20).le)
      (mul_nonneg hm (hK.w_pos 59).le) hG.step
    have hB := (prop_j_implies_local_approx R.Z ((A.pl q).scale_selection ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.frame_point_map q m) hL
    have h5 := prop_i_approx_dist K hK R.Z (opaque_zero_le_t_minus_invR_times_J K dep τ) (coefficient_with_base K dep τ) R.y₀ R.yp (K.scaled_lambda 60) (K.scaled_lambda 60) 100 100 1 1
      weighted_monomial_function R.lie_algebra_data_3 R.det_power_times_gamma.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_weight_bound_6.two_element_finset]
    have hd : dist ((A.pl q).scale_selection ((m : ℝ≥0) • R.yp)) (R.frame_point_map q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) :=
      (scaling_lipschitz_bound_main_implication_chain_2_3 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.scaled_lambda 59) = m * K.scaled_lambda 44 := by
      rw [mul_left_comm, hK.w_power_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have card_lower_bound_3 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.scaled_lambda 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_derived_series_le : K.scaled_lambda 44 ≤ K.lam := (hK.w_antitone (i := 0) (j := 44) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have h_div_le_self : K.scaled_lambda 60 ≤ K.lam := (hK.w_antitone (i := 0) (j := 60) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right card_lower_bound_3 hK.sieve_lambda_positive.le
      linarith [hK.lam_ge_one_parameter_bounds_inequalities]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.power_shift_identity K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.normalized_squared_norm.1.le (by norm_num) (by linarith)
    refine (prop_j_implies_local_approx R.Z (R.frame_point_map q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_mu_bound_2 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_mu_bound_2]
  ·
    intro g hoff
    have trans_basis_struct_2 : transcendence_basis_structure (R.Z ∘ Sum.inl) (S_bound K dep ∘ Sum.inl) 0 :=
      trivial_opaque_structure_instance.var.1 R.Z (S_bound K dep) 0 R.indexed_family_indep ⟨Sum.inl, Sum.inl_injective⟩
    have h_gauge_approx_3 : good_tuple_structure_truncated_gauge_approximation K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (prop_a_implies_approximation K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (S_bound K dep ∘ Sum.inl) 1 trans_basis_struct_2
        (fun α => h_det_norm_lower_bound (Sum.inl α)) h_intro_var_41.card.2.1).2.1
    have h1 := (prop_d_main_chain K hK (index_pair_type_sieve_bilinear_intersection_axioms K dep)).mv (R.Z ∘ Sum.inl) (coefficient_inl K dep τ) R.y₀ (K.scaled_lambda 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.lie_algebra_data
    have h2 := (prop_d_main_chain K hK (index_pair_type_sieve_bilinear_intersection_axioms K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := prop_i_approx_dist K hK (R.Z ∘ Sum.inl) (coefficient_inl K dep τ) (coefficient_inl K dep τ) (g • R.y₀) R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60)
      99 100 1 1 h_gauge_approx_3 h2 R.lie_algebra_data (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.scaled_lambda 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (group_action_scaling_bound g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := prop_i_approx_dist K hK R.Z (opaque_zero_le_t_minus_invR_times_J K dep τ) (opaque_zero_le_t_minus_invR_times_J K dep τ) R.y₀ R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60) 100 100 1 1
      weighted_monomial_function R.lie_algebra_data_3 R.lie_algebra_data_3 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm_from_origin R.y₀.shift_by_neg_mean := by
      have h := dist_nonneg (x := (A.pl q).scale_selection R.y₀) (y := chain_of_boxes.o)
      rwa [surjective_valuation_structure.norm_map_distance_to_origin] at h
    have hgd : 0 ≤ kernel_induced_distance K.S (opaque_zero_le_t_minus_invR_times_J K dep τ) 0 := Real.sqrt_nonneg _
    have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.root_in_subfield.1]
    have h_pos_le : K.scaled_lambda 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.j_positive.le
      have h1 : K.scaled_lambda 73 ≤ K.lam := (hK.w_antitone (i := 0) (j := 73) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have h2 := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.sieve_lambda_positive]
    unfold log_distance_bound main_data_structure_main_implication_chain_2.frame_point_map
    rw [surjective_valuation_structure.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, gauss_valuation_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm_from_origin R.y₀.shift_by_neg_mean) = (m * Real.log (q : ℕ)) * norm_from_origin R.y₀.shift_by_neg_mean := by ring
      _ ≤ K.L * norm_from_origin R.y₀.shift_by_neg_mean := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (kernel_induced_distance K.S (opaque_zero_le_t_minus_invR_times_J K dep τ) 0 + K.scaled_lambda 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * kernel_induced_distance K.S (opaque_zero_le_t_minus_invR_times_J K dep τ) 0 + K.scaled_lambda 73 * K.J := by rw [mul_add, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [h_weight_bound_6.all]

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
