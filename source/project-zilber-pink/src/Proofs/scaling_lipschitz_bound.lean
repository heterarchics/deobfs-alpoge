import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {q : Nat.Primes}

private theorem scaled_map_is_lipschitz (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).g_lipschitz_and_bilinear_bound _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.pl q).sub_unit_trivial y y') (Nat.cast_nonneg m)

private theorem group_action_scaling_bound (g : exists_renaming_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y) = (A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (g • y)) :=
    (matroid_structure_entropy_decomposition_determinant_3.and_b_equivariance (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).nonunit_iff_valuation_lt_one y)).1.symm.trans
      (congrArg (A.pl q).nonunit_iff_valuation_lt_one (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g (m : ℝ≥0) y))
  rw [h]
  exact scaled_map_is_lipschitz m (g • y) y

theorem implication_g_holds_unconditionally : implication_g := by
  intro trivial_opaque_structure_instance filtration_from_base weight_bound_from_filtration prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation_2
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have h_intro_var_57 := filtration_from_base K dep τ hK hS
  have h_weight_bound_8 := weight_bound_from_filtration K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have h_det_norm_lower_bound : ∀ α, K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep α := fun α => (h_intro_var_57.size α).2
  have weighted_monomial_function : compatible_family_truncated_gauge_approximation K.S R.Z (10 * K.π) 0 :=
    (prop_a_implies_approximation K hK R.Z R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) 1 R.indexed_family_indep h_det_norm_lower_bound h_intro_var_57.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := local_bound_propagation_2 K dep τ hK hS q R.Z ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) hloc (div_nonneg hK.normalized_squared_norm.1.le (hK.q_pow_pos 20).le)
      (mul_nonneg hm (hK.w_pos 59).le) hG.step
    have hB := (prop_j_implies_local_approx R.Z ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.scaled_y0 q m) hL
    have h5 := prop_i_approx_dist K hK R.Z (coefficient_zero_on_inr K dep τ) (coefficient_with_base K dep τ) R.y₀ R.yp (K.scaled_lambda 60) (K.scaled_lambda 60) 100 100 1 1
      weighted_monomial_function R.lie_algebra_data_4 R.det_power_times_gamma.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_weight_bound_8.two_element_finset]
    have hd : dist ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) (R.scaled_y0 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) :=
      (scaled_map_is_lipschitz m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.scaled_lambda 59) = m * K.scaled_lambda 44 := by
      rw [mul_left_comm, hK.w_power_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have card_lower_bound_3 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.scaled_lambda 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_derived_series_le : K.scaled_lambda 44 ≤ K.lam := (hK.w_antitone (i := 0) (j := 44) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have h_div_le_self : K.scaled_lambda 60 ≤ K.lam := (hK.w_antitone (i := 0) (j := 60) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right card_lower_bound_3 hK.lam_pos_parameter_bounds_inequalities.le
      linarith [hK.lam_ge_one_parameter_bounds_inequalities]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.power_shift_identity K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.normalized_squared_norm.1.le (by norm_num) (by linarith)
    refine (prop_j_implies_local_approx R.Z (R.scaled_y0 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_mu_bound_2 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_mu_bound_2]
  ·
    intro g hoff
    have trans_basis_struct_2 : realizes_L (R.Z ∘ Sum.inl) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) 0 :=
      trivial_opaque_structure_instance.var.1 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) 0 R.indexed_family_indep ⟨Sum.inl, Sum.inl_injective⟩
    have h_gauge_approx : compatible_family_truncated_gauge_approximation K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (prop_a_implies_approximation K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) 1 trans_basis_struct_2
        (fun α => h_det_norm_lower_bound (Sum.inl α)) h_intro_var_57.card.2.1).2.1
    have h1 := (prop_d_main_chain K hK (index_pair_type_sieve_bilinear_intersection_axioms K dep)).mv (R.Z ∘ Sum.inl) (coefficient_inl K dep τ) R.y₀ (K.scaled_lambda 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.lie_algebra_data_2
    have h2 := (prop_d_main_chain K hK (index_pair_type_sieve_bilinear_intersection_axioms K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := prop_i_approx_dist K hK (R.Z ∘ Sum.inl) (coefficient_inl K dep τ) (coefficient_inl K dep τ) (g • R.y₀) R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60)
      99 100 1 1 h_gauge_approx h2 R.lie_algebra_data_2 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.scaled_lambda 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (group_action_scaling_bound g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := prop_i_approx_dist K hK R.Z (coefficient_zero_on_inr K dep τ) (coefficient_zero_on_inr K dep τ) R.y₀ R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60) 100 100 1 1
      weighted_monomial_function R.lie_algebra_data_4 R.lie_algebra_data_4 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ p_adic_norm_formula R.y₀.is_rat_of := by
      have h := dist_nonneg (x := (A.pl q).nonunit_iff_valuation_lt_one R.y₀) (y := chain_of_boxes.o)
      rwa [theory_with_continuous_lub.dist_projection_to_origin_eq_norm] at h
    have hgd : 0 ≤ h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 := Real.sqrt_nonneg _
    have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.span_inclusion.1]
    have h_pos_le : K.scaled_lambda 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.j_positive.le
      have h1 : K.scaled_lambda 73 ≤ K.lam := (hK.w_antitone (i := 0) (j := 73) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have h2 := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.lam_pos_parameter_bounds_inequalities]
    unfold log_distance_bound main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0
    rw [theory_with_continuous_lub.dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * p_adic_norm_formula R.y₀.is_rat_of) = (m * Real.log (q : ℕ)) * p_adic_norm_formula R.y₀.is_rat_of := by ring
      _ ≤ K.L * p_adic_norm_formula R.y₀.is_rat_of := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 + K.scaled_lambda 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 + K.scaled_lambda 73 * K.J := by rw [mul_add, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [h_weight_bound_8.all]

end bounded_height_framework.E.sieve_parameter_context
