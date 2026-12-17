import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace filtration_bound_F

theorem power_inequality_sqrt_two {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end filtration_bound_F

open filtration_bound_F in
theorem implication_k_holds : implication_k_sieve_bilinear_intersection_axioms := by
  intro prop_chain_e_2 implication_chain_24 key_implies_structure_holds implication_g_prop implication_h j_prop A n ι _ _ K dep τ
    hN hS R q m hG
  unfold lower_bound_on_linear_form
  intro y e h_card_bound_6 he h_intro_bound
  have hML : good_kernel_structure_sieve_bilinear_intersection_axioms K := key_implies_structure_holds K hN
  obtain ⟨term_ffhpmp, -, -⟩ := implication_g_prop K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := term_ffhpmp
  have h_intro_var_26 : K.S.invariant_point_nearby R.I (g • y) (2 * (hermitian_norm y.shift_by_neg_mean + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (prop_chain_e_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 h_intro_bound
      (implication_h K dep τ hN hS R q m g hoff)
  obtain ⟨moller_column_decomposition, modular_difference_expression_derivative, h_poly_expr⟩ := hN.depth
  have h_mul_le_mul_20 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast moller_column_decomposition
  have h_norm_bound_36 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast modular_difference_expression_derivative
  have h_coefficient_bound : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast h_poly_expr
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := power_inequality_sqrt_two hN.q_positive.le h_mul_le_mul_20
  have hs0 : 0 < √2 ^ K.j₀ := (hN.q_pow_pos 21).trans_le hs
  have h_eval_property := hML.mv g y h_card_bound_6.1
  have h_approx_cond : K.approx_condition_D (g • y) := h_eval_property.2.2.2.2 h_card_bound_6
  have hY : 0 ≤ hermitian_norm y.shift_by_neg_mean := sup_det_nonneg _
  have hδ : 0 ≤ 2 * (hermitian_norm y.shift_by_neg_mean + e) := by positivity
  have quadratic_fourier_bound : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.quadratic_fourier_condition := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.q_lower_bound; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (modular_difference_expression_derivative.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num))
      _ ≤ K.S.quadratic_fourier_condition := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_ge_one
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D0_pos.le (one_le_mul_of_one_le_of_one_le (hN.q_pow_ge_one 10) hρ)
  have exists_homogeneous_representative : K.S.entropy_bound_m ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.entropy_bound_m.trans (div_le_self hN.j_positive.le (hN.q_pow_ge_one 60))).trans hN.low.2.2.1).trans hX
  have h_entropy_nonneg : 0 ≤ K.S.entropy_bound_m := by
    have := K.S.f_is_additive.nonneg
    unfold algebraic_cocycle_data.entropy_bound_m
    positivity
  have h_sum_le_height : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.entropy_bound_m) ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := by
    have h_log_height_nonneg_4 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.D0_pos.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.q_pow_pos 42]) (hN.hundred_q_pow_i_le_q_pow_j (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.entropy_bound_m)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul h_norm_bound_36 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 h_log_height_nonneg_4
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.sieve_constant < K.S.card := by
    apply hN.x_lt_card
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_q_pow_i_le_q_pow_j (i := 2) (j := 10) (by norm_num)
      have a2 := hN.hundred_q_pow_i_le_q_pow_j (i := 10) (j := 60) (by norm_num)
      have a3 := hN.q_pow_ge_one 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.sieve_constant ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.twelve_times_sum_over_eta_le_mu hN.sieve_constant.1 (by positivity)
    have phi_preserves_sum_condition := mul_le_mul_of_nonneg_right e1 hN.mu_one_nonneg_parameter_bounds_inequalities
    linarith [hN.mu_ge_one]
  have ha0 : 0 ≤ K.scaled_lambda 11 * K.J := mul_nonneg (hN.w_pos 11).le hN.j_positive.le
  have imaginary_part_inequality : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.q_pow_pos 10).le hN.lam_pos_parameter_bounds_inequalities.le) hN.j_positive.le
  have ha' : 0 ≤ K.scaled_lambda 60 * K.J := mul_nonneg (hN.w_pos 60).le hN.j_positive.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have main := implication_chain_24 K.S R.I _ _ _ _ _ _ (j_prop K dep τ hN hS R q m hG) ha0 imaginary_part_inequality ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (hermitian_norm y.shift_by_neg_mean + e)) e _
    h_approx_cond quadratic_fourier_bound h_sum_le_height h_intro_var_26 hδ he hcard
  simp only [h_eval_property.2.1] at main
  have hvol : (A.prime_subgroup q).atom_2 (R.scaled_y0 q m) = 0 :=
    ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_lub_zero : (A.prime_subgroup q).atom_2 (g • R.scaled_y0 q m) = 0 := (A.degree_scalar_mult q g _).1.trans hvol
  have analytic_approx_2 : A.dual_weighted_def q (g • R.scaled_y0 q m) (g • y) = A.dual_weighted_def q (R.scaled_y0 q m) y :=
    (K.S.f_is_additive.twist.inv q g (R.scaled_y0 q m)).2 y h_card_bound_6.1
  have iterated_tower_bounds_3 := (K.S.f_is_additive.twist.realized_L_lipschitz q (g • R.scaled_y0 q m) (R.scaled_y0 q m) h_lub_zero hvol).2.1 (g • y)
  rw [h_eval_property.2.1, analytic_approx_2] at iterated_tower_bounds_3
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_7 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
  have h_measure_bound_6 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.scaled_lambda 11 * K.J := by
    have h1 := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 (K := K) 0
    have h2 := hN.w_power_shift (a := 2) (i := 11) (j := 13) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.scaled_lambda 13) * K.J := by rw [h1]; ring
      _ = 2 * K.scaled_lambda 11 * K.J := by rw [h2]
  have homogeneous_component_preserved_under_move : Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤
      2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean :=
    calc Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
        ≤ Real.log (q : ℕ) * (hermitian_norm y.shift_by_neg_mean * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * hermitian_norm y.shift_by_neg_mean := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * hermitian_norm y.shift_by_neg_mean :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_support_finite_7
            (mul_nonneg (by positivity) hN.lam_pos_parameter_bounds_inequalities.le)) hY
      _ = 2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by rw [h_measure_bound_6]
  have s1 : -A.dual_weighted_def q (R.scaled_y0 q m) y ≤
      -A.dual_weighted_def q (R.scaled_y0 q m) (g • y) + 2 * K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by
    have := (abs_le.1 iterated_tower_bounds_3).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with h_s_def
  have hJY : 0 ≤ K.J * hermitian_norm y.shift_by_neg_mean := mul_nonneg hN.j_positive.le hY
  have c0 : P / s ≤ K.scaled_lambda 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left imaginary_part_inequality (hN.q_pow_pos 21) hs
      _ = K.scaled_lambda 11 * K.J := by
          rw [hP, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.scaled_lambda 60 * K.J) * hermitian_norm y.shift_by_neg_mean ≤ K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by
    have g1 : (K.j₀ : ℝ) * K.scaled_lambda 60 ≤ K.scaled_lambda 11 :=
      calc (K.j₀ : ℝ) * K.scaled_lambda 60 ≤ (K.Q : ℝ) ^ 2 * K.scaled_lambda 60 :=
            mul_le_mul_of_nonneg_right h_coefficient_bound (hN.w_pos 60).le
        _ = K.scaled_lambda 58 := hN.w_power_shift rfl
        _ ≤ K.scaled_lambda 11 := hN.w_antitone (by norm_num)
    calc (K.j₀ : ℝ) * (K.scaled_lambda 60 * K.J) * hermitian_norm y.shift_by_neg_mean = ((K.j₀ : ℝ) * K.scaled_lambda 60) * (K.J * hermitian_norm y.shift_by_neg_mean) := by
          ring
      _ ≤ K.scaled_lambda 11 * (K.J * hermitian_norm y.shift_by_neg_mean) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.scaled_lambda 11 * K.J * hermitian_norm y.shift_by_neg_mean := by ring
  have c2 : P * (2 * (2 * (hermitian_norm y.shift_by_neg_mean + e)) / s + 2 * (e + K.S.sqrt_eight_lambda_eta)) =
      4 * (P / s) * hermitian_norm y.shift_by_neg_mean + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.sqrt_eight_lambda_eta) := by ring
  have matrix_divisibility_implies_subspace_preservation : 4 * (P / s) * hermitian_norm y.shift_by_neg_mean ≤ 4 * (K.scaled_lambda 11 * K.J) * hermitian_norm y.shift_by_neg_mean :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have scaled_lambda_le_3 : K.scaled_lambda 11 * K.J ≤ P := by
    rw [hP, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lam_pos_parameter_bounds_inequalities.le hN.j_positive.le) (hN.q_pow_ge_one 11)).trans
      (by nlinarith [hN.q_pow_ge_one 10, mul_pos hN.lam_pos_parameter_bounds_inequalities hN.j_positive])
  have four_element_fin_vector : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have box_power := hN.hundred_q_pow_i_le_q_pow_j (i := 10) (j := 11) (by norm_num)
    have box_scalar_multiple : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right box_power (mul_nonneg hN.lam_pos_parameter_bounds_inequalities.le hN.j_positive.le)
      linarith
    linarith
  have shifted_cl_index : P * K.S.sqrt_eight_lambda_eta ≤ K.scaled_lambda 50 * K.J :=
    calc P * K.S.sqrt_eight_lambda_eta ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 imaginary_part_inequality
      _ = K.scaled_lambda 50 * K.J := by
          rw [hP, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
          field_simp
  have main_result_104 : 8 * (K.scaled_lambda 11 * K.J) * hermitian_norm y.shift_by_neg_mean ≤ K.scaled_lambda 10 * K.J * hermitian_norm y.shift_by_neg_mean := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 10) (j := 11) (by norm_num)) hN.j_positive.le
    linarith [ha0]
  have main_classification_result : 2 * (K.scaled_lambda 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 60 * K.J := by
      rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_positive.le hN.lam_ge_one_parameter_bounds_inequalities)
        (hN.q_pow_pos 60).le
    have f2 : K.scaled_lambda 50 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_three_eq_not : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_four_eq_and : 100 * (K.scaled_lambda 41 * K.J) ≤ K.scaled_lambda 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w_strict_shrink (by norm_num)) hN.j_positive.le
    have pair_five_eq_ex : 0 ≤ K.scaled_lambda 41 * K.J := mul_nonneg (hN.w_pos 41).le hN.j_positive.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_104, main_classification_result]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
