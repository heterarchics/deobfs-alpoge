import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences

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

theorem implication_k_holds : implication_k_prop := by
  intro trivial_opaque_structure_instance key_implies_structure_holds implication_g_prop_2 implication_h j_prop A d n ι _ _ K dep τ hN hS R q m hG
  unfold main_inequality_hypothesis_main_implication_chain_2
  intro y e h_card_bound_5 he h_intro_bound
  have hML : key_structure_main_implication_chain_2 K := key_implies_structure_holds K hN
  obtain ⟨term_tsqngf, -, -⟩ := implication_g_prop_2 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := term_tsqngf
  obtain ⟨-, -, -, -, h_master_symmetry, -, -, h_inverse_compat, -⟩ := trivial_opaque_structure_instance.lift_to_QD
  have h_intro_var_19 : ultraproduct_transfer_framework.bounded_by_product_decomp K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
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
  have h_eval_property := hML.mv g y h_card_bound_5.1
  have h_approx_cond : K.approx_condition_D (g • y) := h_eval_property.2.2.2.2 h_card_bound_5
  have hY : 0 ≤ norm_from_origin y.shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have quadratic_fourier_bound : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.cubic_rational_function_identity :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans transfer_prop_a)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.cubic_rational_function_identity := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_ge_one
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D0_pos.le (one_le_mul_of_one_le_of_one_le (hN.q_pow_ge_one 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.entropy_bound_m.trans (div_le_self hN.j_positive.le (hN.q_pow_ge_one 60))).trans hN.low.2.2.1).trans hX
  have h_sum_le_height : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2) ≤ K.S.hensel_lift_main :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right pow_bound_q (by linarith [hN.D0_pos])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.hensel_lift_main := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.sieve_constant < K.S.W.card := by
    apply hN.x_lt_card_bound
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_q_pow_i_le_q_pow_j (i := 1) (j := 10) (by norm_num)
      have a2 := hN.hundred_q_pow_i_le_q_pow_j (i := 10) (j := 60) (by norm_num)
      have a3 := hN.q_pow_ge_one 10
      rw [pow_one] at a1
      linarith [hN.Q_pos]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.sieve_constant ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.sieve_constant.2.1 hN.sieve_constant.1 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right e1 hN.lattice_mu_nonneg
    linarith [hN.mu_ge_one]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.q_pow_pos 8).le hN.sieve_lambda_positive.le) hN.j_positive.le
  have ha' : 0 ≤ K.scaled_lambda 60 * K.J := mul_nonneg (hN.w_pos 60).le hN.j_positive.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have main : -dual_weighted_def d q (R.frame_point_map q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.scaled_lambda 60 * K.J)) * norm_from_origin (g • y).shift_by_neg_mean +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * (e + K.S.trace_and_rank_formula) +
        K.J / (K.Q : ℝ) ^ 60 :=
    h_master_symmetry K.S R.I _ _ _ _ (j_prop K dep τ hN hS R q m hG) ha ha' hμ hN.sieve_constant.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ h_approx_cond.1 h_approx_cond.2.1 h_approx_cond.2.2 quadratic_fourier_bound h_sum_le_height h_intro_var_19 he hcard
  rw [half_pow_sq, h_eval_property.2.1] at main
  have hvol : (A.pl q).atom_2 (R.frame_point_map q m) = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_lub_zero : (A.pl q).atom_2 (g • R.frame_point_map q m) = 0 := (A.degree_scalar_mult q g _).1.trans hvol
  have analytic_approx : dual_weighted_def d q (g • R.frame_point_map q m) (g • y) = dual_weighted_def d q (R.frame_point_map q m) y :=
    (trivial_opaque_structure_instance.exact.t1 A d q g (R.frame_point_map q m)).2.2.1 y h_card_bound_5.1
  have iterated_tower_bounds_2 := (trivial_opaque_structure_instance.exact.t2 A d q (g • R.frame_point_map q m) (R.frame_point_map q m) h_lub_zero hvol).2.1 (g • y)
  rw [h_eval_property.2.1] at iterated_tower_bounds_2
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_7 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
  have h_measure_bound_3 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.scaled_lambda 11 * K.J := by
    have h1 := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 (K := K) 0
    have h2 := hN.w_power_shift (a := 2) (i := 11) (j := 13) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.scaled_lambda 13) * K.J := by rw [h1]; ring
      _ = 2 * K.scaled_lambda 11 * K.J := by rw [h2]
  have homogeneous_component_preserved_under_move : Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.frame_point_map q m) (R.frame_point_map q m)) ≤ 2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean :=
    calc Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.frame_point_map q m) (R.frame_point_map q m))
        ≤ Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_from_origin y.shift_by_neg_mean := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_from_origin y.shift_by_neg_mean :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_support_finite_7
            (mul_nonneg (by positivity) hN.sieve_lambda_positive.le)) hY
      _ = 2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by rw [h_measure_bound_3]
  have s1 : -dual_weighted_def d q (R.frame_point_map q m) y ≤ -dual_weighted_def d q (R.frame_point_map q m) (g • y) + 2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by
    have := (abs_le.1 iterated_tower_bounds_2).1
    rw [analytic_approx] at this
    linarith
  have h_log_height_nonneg_2 : (K.Q : ℝ) ≠ 0 := hN.Q_pos.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.scaled_lambda 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.q_pow_pos 19) h_one_le_k
      _ = K.scaled_lambda 11 * K.J := by
          rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.scaled_lambda 60 * K.J) + 2 * K.scaled_lambda 11 * K.J) * norm_from_origin y.shift_by_neg_mean ≤
      K.scaled_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.w_strict_shrink (i := 11) (j := 60) (by norm_num)
    have a2 := hN.w_strict_shrink (i := 10) (j := 11) (by norm_num)
    have a3 : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 11 * K.J := mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have a_le_t_minus_invR_times_J_with_Q : 100 * (K.scaled_lambda 11 * K.J) ≤ K.scaled_lambda 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.j_positive.le
    have ackermann_bound_by_A := hN.w_pos 11
    nlinarith [hN.j_positive]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.sieve_lambda_positive hN.j_positive
    have box_power : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
      have f2 : K.scaled_lambda 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.j_positive.le
      have parametric_hypotheses_imply_cardinality_bound : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.q_pow_ge_one 8)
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
  have matrix_divisibility_implies_subspace_preservation : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * K.S.trace_and_rank_formula ≤ K.scaled_lambda 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.scaled_lambda 60 * K.J)) * K.S.trace_and_rank_formula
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
    have parametric_hypotheses_imply_cardinality_bound : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_four_eq_and : 100 * (K.scaled_lambda 41 * K.J) ≤ K.scaled_lambda 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w_strict_shrink (by norm_num)) hN.j_positive.le
    have pair_five_eq_ex : 0 ≤ K.scaled_lambda 41 * K.J := mul_nonneg (hN.w_pos 41).le hN.j_positive.le
    linarith
  linarith [main, s1, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector]

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
