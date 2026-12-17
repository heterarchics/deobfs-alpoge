import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace sqrt_two_power_inequality

theorem power_inequality_sqrt_two {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end sqrt_two_power_inequality

open sqrt_two_power_inequality in
theorem implication_k_opaque : prop_hypothesis_chain_3 := by
  intro prop_chain_e_2 implication_chain_2 key_implies_structure_holds implication_g_prop implication_h j_prop A n ι _ _ K dep τ
    hN hS R q m hG
  unfold lower_bound_on_distance
  intro y e h_card_bound_4 he h_intro_bound
  have hML : kernel_properties_structure K := key_implies_structure_holds K hN
  obtain ⟨term_gzbsto, -, -⟩ := implication_g_prop K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := term_gzbsto
  have h_intro_var_12 : K.S.bounded_by_product_decomp R.I (g • y) (2 * (norm_from_origin y.shift_by_neg_mean + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (prop_chain_e_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 h_intro_bound
      (implication_h K dep τ hN hS R q m g hoff)
  obtain ⟨moller_column_decomposition, modular_difference_expression_derivative, h_poly_expr⟩ := hN.depth
  have h_mul_le_mul_14 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast moller_column_decomposition
  have h_norm_bound_14 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast modular_difference_expression_derivative
  have h_coefficient_bound : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast h_poly_expr
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := power_inequality_sqrt_two hN.Q_pos.le h_mul_le_mul_14
  have hs0 : 0 < √2 ^ K.j₀ := (hN.q_pow_pos 21).trans_le hs
  have h_eval_property := hML.mv g y h_card_bound_4.1
  have h_approx_cond : K.approx_condition_D (g • y) := h_eval_property.2.2.2.2 h_card_bound_4
  have hY : 0 ≤ norm_from_origin y.shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have hδ : 0 ≤ 2 * (norm_from_origin y.shift_by_neg_mean + e) := by positivity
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
  have filter_eval_clear_denominator : K.S.entropy_bound_m ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.entropy_bound_m.trans (div_le_self hN.j_positive.le (hN.q_pow_ge_one 60))).trans hN.low.2.2.1).trans hX
  have h_entropy_nonneg : 0 ≤ K.S.entropy_bound_m := by
    have := K.S.f_is_additive.nonneg
    unfold algebraic_cocycle_data.entropy_bound_m
    positivity
  have h_sum_le_height : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.entropy_bound_m) ≤ K.S.hensel_lift_main := by
    have h_log_height_nonneg_3 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.D0_pos.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.q_pow_pos 42]) (hN.hundred_times_pow_Q_le_pow_Q (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.entropy_bound_m)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul h_norm_bound_14 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 h_log_height_nonneg_3
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.hensel_lift_main := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.sieve_constant < K.S.card := by
    apply hN.x_lt_card
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_times_pow_Q_le_pow_Q (i := 2) (j := 10) (by norm_num)
      have a2 := hN.hundred_times_pow_Q_le_pow_Q (i := 10) (j := 60) (by norm_num)
      have a3 := hN.q_pow_ge_one 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.sieve_constant ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.s_bound_le_mu hN.sieve_constant.1 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right e1 hN.lift_mu_nonneg
    linarith [hN.mu_at_least_one_parameter_inequalities_extended]
  have ha0 : 0 ≤ K.scaled_lambda 11 * K.J := mul_nonneg (hN.w_pos 11).le hN.j_positive.le
  have imaginary_part_inequality : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.q_pow_pos 10).le hN.sieve_lambda_positive.le) hN.j_positive.le
  have ha' : 0 ≤ K.scaled_lambda 60 * K.J := mul_nonneg (hN.w_pos 60).le hN.j_positive.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have main := implication_chain_2 K.S R.I _ _ _ _ _ _ (j_prop K dep τ hN hS R q m hG) ha0 imaginary_part_inequality ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (norm_from_origin y.shift_by_neg_mean + e)) e _
    h_approx_cond quadratic_fourier_bound h_sum_le_height h_intro_var_12 hδ he hcard
  simp only [h_eval_property.2.1] at main
  have hvol : (A.prime_subgroup q).atom_2 (R.scaled_y0 q m) = 0 :=
    ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_lub_zero : (A.prime_subgroup q).atom_2 (g • R.scaled_y0 q m) = 0 := (A.degree_scalar_mult q g _).1.trans hvol
  have analytic_approx : A.dual_weighted_def q (g • R.scaled_y0 q m) (g • y) = A.dual_weighted_def q (R.scaled_y0 q m) y :=
    (K.S.f_is_additive.twist.inv q g (R.scaled_y0 q m)).2 y h_card_bound_4.1
  have iterated_tower_bounds_2 := (K.S.f_is_additive.twist.realized_L_lipschitz q (g • R.scaled_y0 q m) (R.scaled_y0 q m) h_lub_zero hvol).2.1 (g • y)
  rw [h_eval_property.2.1, analytic_approx] at iterated_tower_bounds_2
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_2 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
  have h_measure_bound_3 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.scaled_lambda 11 * K.J := by
    have h1 := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 (K := K) 0
    have h2 := hN.pow_Q_shift (a := 2) (i := 11) (j := 13) rfl
    rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.scaled_lambda 13) * K.J := by rw [h1]; ring
      _ = 2 * K.scaled_lambda 11 * K.J := by rw [h2]
  have homogeneous_component_preserved_under_move : Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m)) ≤
      2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean :=
    calc Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * dist (g • R.scaled_y0 q m) (R.scaled_y0 q m))
        ≤ Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_from_origin y.shift_by_neg_mean := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_from_origin y.shift_by_neg_mean :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_support_finite_2
            (mul_nonneg (by positivity) hN.sieve_lambda_positive.le)) hY
      _ = 2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by rw [h_measure_bound_3]
  have s1 : -A.dual_weighted_def q (R.scaled_y0 q m) y ≤
      -A.dual_weighted_def q (R.scaled_y0 q m) (g • y) + 2 * K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by
    have := (abs_le.1 iterated_tower_bounds_2).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with h_s_def
  have hJY : 0 ≤ K.J * norm_from_origin y.shift_by_neg_mean := mul_nonneg hN.j_positive.le hY
  have c0 : P / s ≤ K.scaled_lambda 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left imaginary_part_inequality (hN.q_pow_pos 21) hs
      _ = K.scaled_lambda 11 * K.J := by
          rw [hP, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.scaled_lambda 60 * K.J) * norm_from_origin y.shift_by_neg_mean ≤ K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by
    have g1 : (K.j₀ : ℝ) * K.scaled_lambda 60 ≤ K.scaled_lambda 11 :=
      calc (K.j₀ : ℝ) * K.scaled_lambda 60 ≤ (K.Q : ℝ) ^ 2 * K.scaled_lambda 60 :=
            mul_le_mul_of_nonneg_right h_coefficient_bound (hN.w_pos 60).le
        _ = K.scaled_lambda 58 := hN.pow_Q_shift rfl
        _ ≤ K.scaled_lambda 11 := hN.w_antitone (by norm_num)
    calc (K.j₀ : ℝ) * (K.scaled_lambda 60 * K.J) * norm_from_origin y.shift_by_neg_mean = ((K.j₀ : ℝ) * K.scaled_lambda 60) * (K.J * norm_from_origin y.shift_by_neg_mean) := by
          ring
      _ ≤ K.scaled_lambda 11 * (K.J * norm_from_origin y.shift_by_neg_mean) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.scaled_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by ring
  have c2 : P * (2 * (2 * (norm_from_origin y.shift_by_neg_mean + e)) / s + 2 * (e + K.S.sqrt_eight_lambda_eta)) =
      4 * (P / s) * norm_from_origin y.shift_by_neg_mean + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.sqrt_eight_lambda_eta) := by ring
  have matrix_divisibility_implies_subspace_preservation : 4 * (P / s) * norm_from_origin y.shift_by_neg_mean ≤ 4 * (K.scaled_lambda 11 * K.J) * norm_from_origin y.shift_by_neg_mean :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have scaled_lambda_le_3 : K.scaled_lambda 11 * K.J ≤ P := by
    rw [hP, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.sieve_lambda_positive.le hN.j_positive.le) (hN.q_pow_ge_one 11)).trans
      (by nlinarith [hN.q_pow_ge_one 10, mul_pos hN.sieve_lambda_positive hN.j_positive])
  have four_element_fin_vector : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have exponential_size_bound := hN.hundred_times_pow_Q_le_pow_Q (i := 10) (j := 11) (by norm_num)
    have product_le_exponential : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right exponential_size_bound (mul_nonneg hN.sieve_lambda_positive.le hN.j_positive.le)
      linarith
    linarith
  have shifted_cl_index : P * K.S.sqrt_eight_lambda_eta ≤ K.scaled_lambda 50 * K.J :=
    calc P * K.S.sqrt_eight_lambda_eta ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 imaginary_part_inequality
      _ = K.scaled_lambda 50 * K.J := by
          rw [hP, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
          field_simp
  have main_result_39 : 8 * (K.scaled_lambda 11 * K.J) * norm_from_origin y.shift_by_neg_mean ≤ K.scaled_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.w_strict_shrink (i := 10) (j := 11) (by norm_num)) hN.j_positive.le
    linarith [ha0]
  have main_classification_result : 2 * (K.scaled_lambda 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 60 * K.J := by
      rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_positive.le hN.lam_at_least_1)
        (hN.q_pow_pos 60).le
    have f2 : K.scaled_lambda 50 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have parametric_hypotheses_imply_cardinality_bound : K.scaled_lambda 60 * K.J ≤ K.scaled_lambda 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.j_positive.le
    have pair_four_eq_and : 100 * (K.scaled_lambda 41 * K.J) ≤ K.scaled_lambda 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w_strict_shrink (by norm_num)) hN.j_positive.le
    have pair_five_eq_ex : 0 ≤ K.scaled_lambda 41 * K.J := mul_nonneg (hN.w_pos 41).le hN.j_positive.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_39, main_classification_result]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L)
open bounded_height_framework.G (partition_block is_norm_on_R2)

section
variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n}

private theorem length_valuation_bound (h : K.parameter_bounds_structure) {ℓ N X₀ w_param_3 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (ell_le_l : ℓ ≤ K.L) (h_x_nonneg : 0 ≤ X₀) (h_6 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_nonneg_6 : 0 ≤ w_param_3) (error_upper_bound : w_param_3 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.scaled_lambda 50 * X₀ + K.scaled_lambda 60 * (w_param_3 + 2 * (N * K.scaled_lambda 50)) + 1) ≤
      N * ((K.scaled_lambda 9 - 2 * K.scaled_lambda 10) * K.lam * K.J) := by
  have left_kernel_of_one_minus_eps := h.j_positive
  have is_homogeneous := h.sieve_lambda_positive
  have hQ := h.Q_pos
  have hL := h.L_pos
  have valuation_bound_submodule_2 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg valuation_bound_submodule_2 (mul_nonneg is_homogeneous.le left_kernel_of_one_minus_eps.le)
  have power_shift_identity : (K.Q : ℝ) ^ 8 * K.scaled_lambda 50 = K.scaled_lambda 42 :=
    h.pow_Q_shift (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_power_shift_2 : (K.Q : ℝ) ^ 31 * K.scaled_lambda 73 = K.scaled_lambda 42 :=
    h.pow_Q_shift (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.scaled_lambda 60 = K.scaled_lambda 73 * K.J := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 60
  have b₁ : ℓ * (N * K.scaled_lambda 50 * X₀) ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right ell_le_l h_x_nonneg).trans h_6
    calc ℓ * (N * K.scaled_lambda 50 * X₀) = (N * K.scaled_lambda 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.scaled_lambda 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg valuation_bound_submodule_2 (h.w_pos 50).le)
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) / 2 := by rw [← power_shift_identity]; ring
  have b₂ : ℓ * (K.scaled_lambda 60 * (w_param_3 + 2 * (N * K.scaled_lambda 50))) ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := by
    have scaled_lambda_le_2 : K.scaled_lambda 50 ≤ K.lam := (h.w_antitone (Nat.zero_le 50)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
    have opaque_X_property_from_group_data : w_param_3 + 2 * (N * K.scaled_lambda 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left scaled_lambda_le_2 valuation_bound_submodule_2
      linarith
    have card_lower_bound_2 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_times_pow_Q_le_pow_Q (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.q_at_least_one]
    have h_div_le_self := (h.w_pos 60).le
    have h_pos_le := (h.w_pos 73).le
    calc ℓ * (K.scaled_lambda 60 * (w_param_3 + 2 * (N * K.scaled_lambda 50)))
        ≤ K.L * (K.scaled_lambda 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul ell_le_l (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_div_le_self)
            (mul_nonneg h_div_le_self (add_nonneg h_nonneg_6
              (mul_nonneg zero_le_two (mul_nonneg valuation_bound_submodule_2 (h.w_pos 50).le)))) hL.le
      _ = (K.scaled_lambda 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.scaled_lambda 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.scaled_lambda 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.scaled_lambda 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card_lower_bound_2 h_pos_le) hP
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) := by rw [← h_power_shift_2]; ring
  have b₃ : ℓ ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := by
    have length_le_diam : K.L ≤ K.J := div_le_self left_kernel_of_one_minus_eps.le (h.q_pow_ge_one 13)
    have h1 : 1 ≤ K.scaled_lambda 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.w_ge_one_bounded (by norm_num)) hN) h.lam_at_least_1
    calc ℓ ≤ K.J := ell_le_l.trans length_le_diam
      _ ≤ (K.scaled_lambda 42 * N * K.lam) * K.J := le_mul_of_one_le_left left_kernel_of_one_minus_eps.le h1
      _ = K.scaled_lambda 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.scaled_lambda 10 + 3 * K.scaled_lambda 42 ≤ K.scaled_lambda 9 := by
    have c₁ := h.w_strict_shrink (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w_strict_shrink (i := 41) (j := 42) (by norm_num)
    have c₃ := h.w_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.w_pos 9, h.w_pos 10, h.w_pos 42]
  have mul_le_mul_right_6 := mul_le_mul_of_nonneg_right hm hP
  have scaled_lambda_nonneg_2 : 0 ≤ K.scaled_lambda 42 * (N * (K.lam * K.J)) := mul_nonneg (h.w_pos 42).le hP
  have hsplit : ℓ * (N * K.scaled_lambda 50 * X₀ + K.scaled_lambda 60 * (w_param_3 + 2 * (N * K.scaled_lambda 50)) + 1) =
      ℓ * (N * K.scaled_lambda 50 * X₀) + ℓ * (K.scaled_lambda 60 * (w_param_3 + 2 * (N * K.scaled_lambda 50))) + ℓ := by ring
  have hgoal : N * ((K.scaled_lambda 9 - 2 * K.scaled_lambda 10) * K.lam * K.J) =
      K.scaled_lambda 9 * (N * (K.lam * K.J)) - 2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) := by ring
  have scaled_lambda_bound : 2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) + 3 * (K.scaled_lambda 42 * (N * (K.lam * K.J))) ≤
      K.scaled_lambda 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.scaled_lambda 10 + 3 * K.scaled_lambda 42) * (N * (K.lam * K.J)) =
        2 * (K.scaled_lambda 10 * (N * (K.lam * K.J))) + 3 * (K.scaled_lambda 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem filtration_bound_composed_instance : implication_l_sieve_bilinear_intersection_axioms := by
  intro filtration_from_base weight_bound_from_filtration existence_from_bounds prop_f_sieve_bilinear h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have zeta_norm_bounds := filtration_from_base K dep τ h hs
  have product_at_index_definition := weight_bound_from_filtration K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have nonneg_l : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation
  have ell_le_l : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.root_in_subfield.1])
  obtain ⟨a, a_exists, witness_component, h_obtained, h_last_component_7⟩ :=
    existence_from_bounds K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have lie_algebra_data_2 : K.circuit_decomposition_def R.Z (K.prodLift_x (connected_decomposition_group_action K dep)) a y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) :=
    prop_f_sieve_bilinear K h (pair_def K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.indexed_family_indep.1 zeta_norm_bounds.fin3_embedding_injective zeta_norm_bounds.kind.2
      a_exists witness_component hy
  have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation R.Z ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K h).2 R.Z (S_bound K dep) R.indexed_family_indep zeta_norm_bounds.card.1).1 (fun α => (zeta_norm_bounds.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_times_pow_Q_le_pow_Q_nat (i := 10) (j := 59) (by norm_num)
    have h2 := h.q_pow_ge_one_nat 10
    omega
  have dst := (prop_i_approx_dist K h R.Z (K.prodLift_x (connected_decomposition_group_action K dep)) a (index_two K dep τ) y R.y₀ (N * K.scaled_lambda 50) (K.scaled_lambda 60)
    10 100 (K.Q ^ 10) 1 flat_case_split lie_algebra_data_2 R.lie_algebra_data_3 le_rfl (by norm_num) hc).2.1
  have eval_right_branch := ((A.prime_subgroup q).parallelogram_and_inner_product_inequality y ((m : ℝ≥0) • R.y₀)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at eval_right_branch
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * inner_product_form y.shift_by_neg_mean R.y₀.shift_by_neg_mean) ≤
      Real.log ((q : ℕ) : ℝ) * (A.prime_subgroup q).b y (R.scaled_y0 q m) :=
    mul_le_mul_of_nonneg_left eval_right_branch nonvanishing_log_representation
  have h_x_nonneg : 0 ≤ weighted_distance K.S (index_two K dep τ) 0 := by unfold weighted_distance; exact Real.sqrt_nonneg _
  have h_nonneg_6 : 0 ≤ weighted_distance K.S a 0 := by unfold weighted_distance; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (atom_collection K.S (fun x => (a x : ℝ))
      (fun x => (index_two K dep τ x : ℝ)) - (N * K.scaled_lambda 50 * weighted_distance K.S (index_two K dep τ) 0 +
        K.scaled_lambda 60 * (weighted_distance K.S a 0 + 2 * (N * K.scaled_lambda 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * inner_product_form y.shift_by_neg_mean R.y₀.shift_by_neg_mean :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) nonneg_l
  have h_sum_bound_3 := length_valuation_bound h (N := N) (Nat.one_le_cast.2 hN) nonneg_l ell_le_l h_x_nonneg product_at_index_definition.all h_nonneg_6 h_obtained
  linarith [h_last_component_7, hI, hb, h_sum_bound_3]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem locality_of_finite_composition {σ : Type} [Finite σ] (Z : σ → integer_valued_function) (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp f

private theorem commutation_of_map_and_transform {σ τ : Type} (g : exists_renaming_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) :
    transformed_process g (canonical_choice φ Z) = canonical_choice φ (transformed_process g Z) :=
  rfl

theorem filtration_weight_approximation_implication : implication_m_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_23 h_degree_bound_8 mid_bound h_ideal A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_25, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj,
    h_theta_transform, -, -, -, -, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨defect_function, term_hgceab, h_theta_3⟩, h_intro_var_9, -⟩ := h_ideal K dep τ hN hS R q m hG
  have hr_applied := h_intro_var_23 K dep τ hN hS
  have sl_condition := h_degree_bound_8 K dep τ hN hS
  have morphism_evaluation_at_points : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_2 : separates_points_by_algebra_maps (fun β : partition_block dep => (Sum.inr (β, false) : connected_decomposition_group_action K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ (β : partition_block dep) (I : K.C), |((y (G.partition_block.fst_2 β) I : ℤ) : ℝ)| *
      Real.exp (S_bound K dep (.inr (β, true)) + 2 * K.x * K.r + K.growth_rate_param) ≤
        Real.exp (S_bound K dep (.inr (β, false))) := by
    intro β I
    simp only [S_bound]
    calc |((y (G.partition_block.fst_2 β) I : ℤ) : ℝ)| * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.bound_value := Real.exp_le_exp.2 (by linarith [hN.root_in_subfield.1, hN.root_in_subfield.2.2.2.1])
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists⟩ := ((mid_bound K hN).2 R.Z (S_bound K dep) R.indexed_family_indep hr_applied.card.1).2.2
    (fun β : partition_block dep => (Sum.inr (β, false) : connected_decomposition_group_action K dep)) (fun β => .inr (β, true))
    (fun β => y (G.partition_block.fst_2 β)) h_last_2 h_size_param
  have hW : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring R.Z) (canonical_choice (lifted_integer_map K dep y) R.Z) (K.π / 4) := h_lift_exists
  have twisted_steps_complement : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => canonical_choice (lifted_integer_map K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_covariance _ _ _ hW fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) v => v (.inl x.1, x.2)
  have h_canonical_choice_eq : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => canonical_choice (lifted_integer_map K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x.1 x.2
  rw [h_canonical_choice_eq] at twisted_steps_complement
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60) :=
    h_intro_var_9 inverse_and_lift_in_subring (le_trans twisted_steps_complement (by linarith))
  refine ⟨defect_function⁻¹ * inverse_and_lift_in_subring * defect_function, ?_, ?_⟩
  ·
    have hdist : dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m) ≤
        2 * dist (defect_function • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      calc dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m)
          = dist (inverse_and_lift_in_subring • defect_function • R.scaled_y0 q m) (defect_function • R.scaled_y0 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul defect_function, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • defect_function • R.scaled_y0 q m) (inverse_and_lift_in_subring • R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) +
            dist (R.scaled_y0 q m) (defect_function • R.scaled_y0 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (defect_function • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
            rw [_root_.dist_smul, dist_comm (R.scaled_y0 q m)]; ring
    have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_norm_bound : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
    have left_kernel_of_one_minus_eps := hN.j_positive
    have h_block_one : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.scaled_lambda 11 * K.J := by
      have h1 : K.L * K.scaled_lambda 0 = K.scaled_lambda 13 * K.J := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 0
      have h2 : (K.Q : ℝ) ^ 2 * K.scaled_lambda 13 = K.scaled_lambda 11 := hN.pow_Q_shift rfl
      rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.scaled_lambda 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_power_shift_2 : K.L * K.scaled_lambda 60 = K.scaled_lambda 73 * K.J := growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13 60
    have h_pos_le : K.scaled_lambda 73 ≤ K.scaled_lambda 11 := hN.w_antitone (by norm_num)
    have hd_one_one : 100 * K.scaled_lambda 11 ≤ K.scaled_lambda 10 := hN.w_strict_shrink (by norm_num)
    have h_n_pos_2 := hN.w_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.Q_pos.le 2) hN.sieve_lambda_positive.le))
        (mul_nonneg (by norm_num) (hN.w_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.scaled_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have positivity_and_upper_bound : twisted_all_steps_in_complement (transformed_process defect_function R.F) (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
        compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (pair_def K dep τ x.1, x.2))
        (K.π / 4) :=
      h_covariance _ _ _ term_hgceab fun (x : is_norm_on_R2 dep × K.C) v => v (pair_def K dep τ x.1, x.2)
    have h_loc_transformed : ∀ x, Loc (transformed_process defect_function R.F x) := fun x => (morphism_evaluation_at_points _).loc_rename defect_function
    have h_poly_eval_loc : ∀ x : is_norm_on_R2 dep × K.C, Loc (fun ω : product_finite_type =>
        compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (pair_def K dep τ x.1, x.2)) :=
      fun x => locality_of_finite_composition R.Z morphism_evaluation_at_points fun v =>
        compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) v (pair_def K dep τ x.1, x.2)
    have E2 := h_extra_25 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc positivity_and_upper_bound
    have weight_decomposition_proximity : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (pair_def K dep τ x.1, x.2)))
        (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (lifted_integer_map K dep y fun α => R.Z α ω)
            (pair_def K dep τ x.1, x.2)) (K.π / 4) :=
      h_covariance _ _ _ hW fun (x : is_norm_on_R2 dep × K.C) v =>
        compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) v (pair_def K dep τ x.1, x.2)
    have valuation_integrality_spectral : (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (lifted_integer_map K dep y fun α => R.Z α ω)
            (pair_def K dep τ x.1, x.2)) =
        canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
            compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (pair_def K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance _ _ _ (h_axioms_conj _ _ _ positivity_and_upper_bound) fun (x : is_norm_on_R2 dep × K.C) v =>
      lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have T : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F))
        (canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process defect_function R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_theta_transform _ _ _ _ _ (h_theta_transform _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ x, Loc (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F) x) := fun x => ((morphism_evaluation_at_points _).loc_rename defect_function).loc_rename inverse_and_lift_in_subring
    have h_loc_all : ∀ x, Loc (canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
        (transformed_process defect_function R.F) x) := fun x =>
      locality_of_finite_composition (transformed_process defect_function R.F) h_loc_transformed fun v =>
        lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have E7 := h_extra_25 _ _ _ defect_function⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process defect_function⁻¹ (transformed_process defect_function R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) R.F = transformed_process defect_function⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F)) := by
      rw [hComp, hComp]
    rw [commutation_of_map_and_transform, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
