import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

theorem nat_less_than_two_pow_main_implication_chain_2 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := nat_less_than_two_pow_main_implication_chain_2 x
    rw [pow_succ]
    linarith

theorem pow_nineteen_log_bound (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem double_log_bound_for_Q_fifty {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem log_linear_bound_main_implication_chain_2 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (nat_less_than_two_pow_main_implication_chain_2 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem implication_k_holds : implication_k_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance key_implies_structure_holds implication_g_prop implication_h j_prop A d n ι _ _ K dep τ hN hS R q m hG
  unfold lower_bound_on_linear_form
  intro y e h_card_bound_6 he h_intro_bound
  have hML : good_kernel_structure_sieve_bilinear_intersection_axioms K := key_implies_structure_holds K hN
  obtain ⟨term_ffhpmp, -, -⟩ := implication_g_prop K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := term_ffhpmp
  obtain ⟨-, -, -, -, h_master_symmetry, -, -, h_inverse_compat, -⟩ := trivial_opaque_structure_instance.lift_to_QD
  have h_intro_var_26 : ultraproduct_transfer_framework.invariant_point_nearby K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := h_inverse_compat K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 h_intro_bound
      (implication_h K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have from_membership := pow_nineteen_log_bound K.Q
  have transfer_prop_a := double_log_bound_for_Q_fifty (le_trans (by norm_num) hN.q_lower_bound)
  have k_at_least_three := log_linear_bound_main_implication_chain_2 (le_trans (by norm_num) hN.q_lower_bound)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at from_membership transfer_prop_a k_at_least_three
  have h_one_le_k : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast from_membership
  have pow_bound_q : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast transfer_prop_a
  have two_k_le_38kq : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast k_at_least_three
  have half_pow_sq : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_eval_property := hML.mv g y h_card_bound_6.1
  have h_approx_cond : K.approx_condition_D (g • y) := h_eval_property.2.2.2.2 h_card_bound_6
  have hY : 0 ≤ hermitian_norm y.shift_by_neg_mean := sup_det_nonneg _
  have quadratic_fourier_bound : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.quadratic_fourier_condition :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans transfer_prop_a)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.quadratic_fourier_condition := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_ge_one
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D0_pos.le (one_le_mul_of_one_le_of_one_le (hN.q_pow_ge_one 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.entropy_bound_m.trans (div_le_self hN.j_positive.le (hN.q_pow_ge_one 60))).trans hN.low.2.2.1).trans hX
  have h_sum_le_height : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) ^ 2) ≤ K.S.data_structure_height_bounds_and_theta_series_approximation :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right pow_bound_q (by linarith [hN.D0_pos])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.sieve_constant < K.S.W.card := by
    apply hN.x_lt_card
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_q_pow_i_le_q_pow_j (i := 1) (j := 10) (by norm_num)
      have a2 := hN.hundred_q_pow_i_le_q_pow_j (i := 10) (j := 60) (by norm_num)
      have a3 := hN.q_pow_ge_one 10
      rw [pow_one] at a1
      linarith [hN.q_positive]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.sieve_constant ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.sieve_constant.2.1 hN.sieve_constant.1 (by positivity)
    have phi_preserves_sum_condition := mul_le_mul_of_nonneg_right e1 hN.mu_one_nonneg_parameter_bounds_inequalities
    linarith [hN.mu_ge_one]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.q_pow_pos 8).le hN.lam_pos_parameter_bounds_inequalities.le) hN.j_positive.le
  have ha' : 0 ≤ K.scaled_lambda 60 * K.J := mul_nonneg (hN.w_pos 60).le hN.j_positive.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have main : -dual_weighted_def d q (R.scaled_y0 q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.scaled_lambda 60 * K.J)) * hermitian_norm (g • y).shift_by_neg_mean +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * (e + K.S.sqrt_eight_lambda_eta) +
        K.J / (K.Q : ℝ) ^ 60 :=
    h_master_symmetry K.S R.I _ _ _ _ (j_prop K dep τ hN hS R q m hG) ha ha' hμ hN.sieve_constant.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ h_approx_cond.1 h_approx_cond.2.1 h_approx_cond.2.2 quadratic_fourier_bound h_sum_le_height h_intro_var_26 he hcard
  rw [half_pow_sq, h_eval_property.2.1] at main
  have hvol : (A.pl q).atom_2 (R.scaled_y0 q m) = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_lub_zero : (A.pl q).atom_2 (g • R.scaled_y0 q m) = 0 := (A.degree_scalar_mult q g _).1.trans hvol
  have analytic_approx_2 : dual_weighted_def d q (g • R.scaled_y0 q m) (g • y) = dual_weighted_def d q (R.scaled_y0 q m) y :=
    (trivial_opaque_structure_instance.exact.t1 A d q g (R.scaled_y0 q m)).2.2.1 y h_card_bound_6.1
  have iterated_tower_bounds_3 := (trivial_opaque_structure_instance.exact.t2 A d q (g • R.scaled_y0 q m) (R.scaled_y0 q m) h_lub_zero hvol).2.1 (g • y)
  rw [h_eval_property.2.1] at iterated_tower_bounds_3
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_7 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
  have h_measure_bound_6 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.scaled_lambda 11 * K.J := by
    have h1 := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 (K := K) 0
    have h2 := hN.w_power_shift (a := 2) (i := 11) (j := 13) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.scaled_lambda 13) * K.J := by rw [h1]; ring
      _ = 2 * K.scaled_lambda 11 * K.J := by rw [h2]
  have homogeneous_component_preserved_under_move : Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤ 2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean :=
    calc Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
        ≤ Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * hermitian_norm y.shift_by_neg_mean := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * hermitian_norm y.shift_by_neg_mean :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_support_finite_7
            (mul_nonneg (by positivity) hN.lam_pos_parameter_bounds_inequalities.le)) hY
      _ = 2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by rw [h_measure_bound_6]
  have s1 : -dual_weighted_def d q (R.scaled_y0 q m) y ≤ -dual_weighted_def d q (R.scaled_y0 q m) (g • y) + 2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by
    have := (abs_le.1 iterated_tower_bounds_3).1
    rw [analytic_approx_2] at this
    linarith
  have h_log_height_nonneg_2 : (K.Q : ℝ) ≠ 0 := hN.q_positive.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.scaled_lambda 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.q_pow_pos 19) h_one_le_k
      _ = K.scaled_lambda 11 * K.J := by
          rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.scaled_lambda 60 * K.J) + 2 * K.scaled_lambda 11 * K.J) * hermitian_norm y.shift_by_neg_mean ≤
      K.scaled_lambda 10 * K.J * hermitian_norm y.shift_by_neg_mean := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.w_strict_shrink (i := 11) (j := 60) (by norm_num)
    have a2 := hN.w_strict_shrink (i := 10) (j := 11) (by norm_num)
    have a3 : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 11 * K.J := mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have a_le_t_minus_invR_times_J_with_Q : 100 * (K.scaled_lambda 11 * K.J) ≤ K.scaled_lambda 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.j_positive.le
    have iterated_double_bound_ackermann_five := hN.w_pos 11
    nlinarith [hN.j_positive]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.lam_pos_parameter_bounds_inequalities hN.j_positive
    have box_power : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have f2 : K.scaled_lambda 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.j_positive.le
      have pair_three_eq_not : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.q_pow_ge_one 8)
      linarith
    have box_scalar_multiple : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have card_le_two_pow_threshold : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.hundred_q_pow_i_le_q_pow_j (i := 9) (j := 10) (by norm_num)
      have g2 := hN.hundred_q_pow_i_le_q_pow_j (i := 10) (j := 11) (by norm_num)
      have eta2_over_eta3_cubed := hN.q_pow_pos 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul box_scalar_multiple box_power (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right card_le_two_pow_threshold hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have matrix_divisibility_implies_subspace_preservation : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * K.S.sqrt_eight_lambda_eta ≤ K.scaled_lambda 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * K.S.sqrt_eight_lambda_eta
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.scaled_lambda 49 * K.J := by
          rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
          field_simp
  have four_element_fin_vector : K.scaled_lambda 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 60 * K.J := by
      rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_positive.le hN.lam_ge_one_parameter_bounds_inequalities) (hN.q_pow_pos 60).le
    have f2 : K.scaled_lambda 49 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_three_eq_not : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_four_eq_and : 100 * (K.scaled_lambda 41 * K.J) ≤ K.scaled_lambda 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w_strict_shrink (by norm_num)) hN.j_positive.le
    have pair_five_eq_ex : 0 ≤ K.scaled_lambda 41 * K.J := mul_nonneg (hN.w_pos 41).le hN.j_positive.le
    linarith
  linarith [main, s1, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector]

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
