import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)
open bounded_height_framework.G (partition_block seminorm_structure)

namespace group_action_distance_bound_sieve_bilinear_intersection_axioms_2

variable {A : masking_structure} {q : Nat.Primes}

theorem scaled_map_is_lipschitz (m : ℕ) (y y' : A.M.F) :
    dist ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.filter_add_step q).g_lipschitz_and_bilinear_bound _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (A.filter_add_step q).sub_unit_trivial y y') (Nat.cast_nonneg m)

theorem group_action_scaling_bound (g : exists_renaming_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y) = (A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (g • y)) :=
    (A.and_b_equivariance q g ((m : ℝ≥0) • y) y ((A.filter_add_step q).nonunit_iff_valuation_lt_one y)).1.symm.trans
      (congrArg (A.filter_add_step q).nonunit_iff_valuation_lt_one (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g (m : ℝ≥0) y))
  rw [h]
  exact scaled_map_is_lipschitz m (g • y) y

end group_action_distance_bound_sieve_bilinear_intersection_axioms_2

open group_action_distance_bound_sieve_bilinear_intersection_axioms_2 in
theorem implication_g_holds_unconditionally : implication_g := by
  intro filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation_2 A n ι _ _ K dep τ hK hS R q m hG
  have h_intro_var_57 := filtration_from_base K dep τ hK hS
  have h_weight_bound_8 := weight_bound_from_filtration K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have h_det_norm_lower_bound : ∀ α, K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep α := fun α => (h_intro_var_57.size α).2
  have weighted_monomial_function : K.S.compatible_family_truncated_gauge_approximation R.Z ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K hK).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) R.indexed_family_indep h_intro_var_57.card.1).1 h_det_norm_lower_bound 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := local_bound_propagation_2 K dep τ hK hS q R.Z ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) hloc (div_nonneg hK.normalized_squared_norm.1.le (hK.q_pow_pos 20).le)
      (mul_nonneg hm (hK.w_pos 59).le) hG.step
    have hB := (prop_j_implies_local_approx R.Z ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.scaled_y0 q m) hL
    have h5 := prop_i_approx_dist K hK R.Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) (coefficient_with_base K dep τ) R.y₀ R.yp (K.scaled_lambda 60) (K.scaled_lambda 60)
      100 100 1 1 weighted_monomial_function R.lie_algebra_data_4 R.det_power_times_gamma.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_weight_bound_8.two_element_finset]
    have hd : dist ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp)) (R.scaled_y0 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) :=
      (scaled_map_is_lipschitz m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.scaled_lambda 59) = m * K.scaled_lambda 44 := by
      rw [mul_left_comm, hK.w_power_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have card_lower_bound_3 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.scaled_lambda 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_derived_series_le : K.scaled_lambda 44 ≤ K.lam :=
        (hK.w_antitone (i := 0) (j := 44) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have h_div_le_self : K.scaled_lambda 60 ≤ K.lam :=
        (hK.w_antitone (i := 0) (j := 60) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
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
    have trans_basis_struct_2 : realizes_L (R.Z ∘ Prod.map Sum.inl id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl)) 0 :=
      bounded_height_framework.E.all_axioms_conjunction_holds.1 R.Z _ 0 R.indexed_family_indep
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_gauge_approx : K.S.compatible_family_truncated_gauge_approximation (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((h_sieve_axioms K hK).2 _ (weight_function_sieve_bilinear_intersection_axioms K dep ∘ Sum.inl) trans_basis_struct_2 h_intro_var_57.card.2.1).1 (fun α => h_det_norm_lower_bound _) 10
        (by norm_num)
    have pullback_pos_def_instance : compatible_weight_transfer id (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_y_bound_3 : bounded_prime_predicate (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (primrec_fst_of_tuple id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (prop_d_main_chain K hK (R.Z ∘ Prod.map Sum.inl id) (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) g (coefficient_inl K dep τ) R.y₀ (K.scaled_lambda 60) 99 1 1
      (fun α => hloc _) h_y_bound_3 pullback_pos_def_instance R.lie_algebra_data_2
    have h3 := prop_i_approx_dist K hK (R.Z ∘ Prod.map Sum.inl id) (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (coefficient_inl K dep τ) (coefficient_inl K dep τ)
      (g • R.y₀) R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60) 99 100 1 1 h_gauge_approx h2 R.lie_algebra_data_2 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.scaled_lambda 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (group_action_scaling_bound g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := prop_i_approx_dist K hK R.Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) (coefficient_zero_on_inr K dep τ) R.y₀ R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60)
      100 100 1 1 weighted_monomial_function R.lie_algebra_data_4 R.lie_algebra_data_4 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ p_adic_norm_formula R.y₀.is_rat_of := by
      have h := dist_nonneg (x := (A.filter_add_step q).nonunit_iff_valuation_lt_one R.y₀) (y := chain_of_boxes.o)
      rwa [theory_with_continuous_lub.dist_projection_to_origin_eq_norm] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.span_inclusion.1]
    unfold log_distance_bound main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0
    rw [theory_with_continuous_lub.dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * p_adic_norm_formula R.y₀.is_rat_of) = (m * Real.log (q : ℕ)) * p_adic_norm_formula R.y₀.is_rat_of := by ring
      _ ≤ K.L * p_adic_norm_formula R.y₀.is_rat_of := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 + K.scaled_lambda 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 + K.scaled_lambda 73 * K.J := by rw [mul_add, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_pos_le : K.scaled_lambda 73 ≤ K.lam :=
            (hK.w_antitone (i := 0) (j := 73) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
          have z_sub_x_ne_zero := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at z_sub_x_ne_zero
          have h_compat_2 : K.scaled_lambda 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lam_pos_parameter_bounds_inequalities]) hK.j_positive.le
          linarith [h_weight_bound_8.all]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
