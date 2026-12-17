import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

private theorem addition_preserves_step_function_norm {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ w.shift_by_neg_mean = (u ⊞₂ w).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute,
    normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem sqrt_bound_from_quadratic_inequality {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have corollary_Q : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem implication_n_holds_main_implication_chain_2 : implication_n := by
  intro filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ hK hS R q m hg ω hω nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x hx
  have hR := filtration_from_base K dep τ hK hS
  have hG := weight_bound_from_filtration K dep τ hK hS
  have L := prop_d_main_chain K hK R.F (K.row_at_label (almost_commutes_with_matrix dep))
  have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation R.F ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K hK).2 R.F (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) R.transcendence_basis hR.card.2.2).1
      (fun α => (hR.size (lift_to_extended_index K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.circuit_decomposition_def R.F (K.row_at_label (almost_commutes_with_matrix dep)) (coefficient_true_branch K dep τ ω) (R.Θ ω) (K.scaled_lambda 60) 100 1 := R.lie_algebra_data_field ω
  have h_alpha_coord_eq := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_power_ineq_2 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.q_pow_ge_one_nat 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_recurrence_step : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_q_pow_i_le_q_pow_j_nat (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have h_flat_case_result := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 100 10 _ _ flat_case_split hΘ h_alpha_coord_eq (by norm_num) (by norm_num) h_power_ineq_2
  have standard_derivative_on_ratfunc := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 10 10 _ _ flat_case_split hx hx (by norm_num) (by norm_num) h_recurrence_step
  have h_total_degree_bound_2 := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 100 100 _ _ flat_case_split hΘ hΘ (by norm_num) (by norm_num) q0
  have omega_bound : ∀ β : partition_block dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.partition_block.fst_2 β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.partition_block.fst_2 β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have prod_X_over_list := (hG.weight_bound_2 1 0 (fun β => ω (G.partition_block.fst_2 β)) omega_bound).1
  simp only [Nat.cast_one, one_smul, one_mul] at prod_X_over_list
  have h_g_prop := hG.weight_bound_condition_2 ω hω
  have hg_omega := hG.kernel_distance_bound ω
  have hQ := hK.q_at_least_100
  have is_homogeneous_2 := hK.lam_ge_one_parameter_bounds_inequalities
  have left_kernel_of_one_minus_eps := hK.j_positive
  have l_pos := hK.L_pos
  have antitone_bound := (hK.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
  have h_antitone_le := (hK.w_antitone (Nat.zero_le 50)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
  have antitone_at_37 := (hK.w_antitone (Nat.zero_le 37)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
  have h_lam_nonneg : 0 ≤ K.lam := hK.lam_pos_parameter_bounds_inequalities.le
  have h_lam_bound_3 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_lam_nonneg
  have h_lam_bound : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_lam_nonneg
  have box_theta_transform : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_lam_nonneg
  have denominator_bound_bound_expression_positivity : ((K.Q ^ 13 : ℕ) : ℝ) * K.scaled_lambda 50 = K.scaled_lambda 37 := by
    rw [Nat.cast_pow]; exact hK.w_power_shift rfl
  have hnx : poly_resultant x.shift_by_neg_mean ≤ K.Q * K.lam := by
    have := (abs_le.1 standard_derivative_on_ratfunc.2.2.1).2
    linarith
  have hnt : poly_resultant (R.Θ ω).shift_by_neg_mean ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_total_degree_bound_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_flat_case_result.1).2
    linarith
  have hdc : dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.top_val) _ _).trans hD
  have h_descent_approx : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean := step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps _ _
  rw [h_descent_approx] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have nonvanishing_log_representation : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have m_log_q_le_k : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.root_in_subfield.1))
  have h_lo := hg.lo
  have lqlam_eq_j : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.scaled_lambda 11 * K.J := by
    simp only [growth_data_sorting_network_permutation_bounds.L, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; field_simp
  have h_l_times_q_pow : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.q_pow_thirteen_times_l_equals_j
  have scaled_lambda_antitone : K.scaled_lambda 11 ≤ K.scaled_lambda 10 := hK.w_antitone (by norm_num)
  have h_k_pos_ten := hK.w_pos 10
  have h_w_pos := hK.w_pos 11
  have triangular_map : poly_resultant (R.Θ ω).shift_by_neg_mean ≤ (K.Q : ℝ) ^ 13 * poly_resultant x.shift_by_neg_mean + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : poly_resultant (R.Θ ω).shift_by_neg_mean ≤ dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) +
        poly_resultant (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) := dist_triangle _ _ _
    rw [normed_smul_metric_space.norm_smul_normed_cone_structure, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.scaled_y0_plus_theta q m ω) (R.scaled_y0 q m) ≤ m * poly_resultant (R.Θ ω).shift_by_neg_mean := by
      unfold main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0_plus_theta main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0
      rw [normed_smul_metric_space.smul_sup_2]
      refine ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
      rw [← addition_preserves_step_function_norm, dist_comm, normed_smul_metric_space.dist_self_add_eq_norm, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd nonvanishing_log_representation.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * poly_resultant (R.Θ ω).shift_by_neg_mean ≤ K.L * poly_resultant (R.Θ ω).shift_by_neg_mean :=
      mul_le_mul_of_nonneg_right m_log_q_le_k (norm_nonneg_normed_cone_structure_2 _)
    have h₃ := mul_le_mul_of_nonneg_left triangular_map l_pos.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * poly_resultant x.shift_by_neg_mean + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * poly_resultant x.shift_by_neg_mean + 8 / 10 * (K.scaled_lambda 11 * K.J) := by
      rw [← lqlam_eq_j, ← h_l_times_q_pow]; ring
    have h₅ : K.scaled_lambda 11 * K.J ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right scaled_lambda_antitone left_kernel_of_one_minus_eps.le
    have h₆ : 0 ≤ K.scaled_lambda 11 * K.J := by positivity
    linarith
  ·
    unfold main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0_plus_theta main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0
    rw [normed_smul_metric_space.smul_sup_2]
    have g1 := K.S.f_is_additive.twist.upper_set q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at g1
    have my : K.good_sequence_condition_witness_weighted_valuation 1 R.y₀ := R.lie_algebra_data.1
    have mΘ : K.good_sequence_condition_witness_weighted_valuation 1 (R.Θ ω) := (R.lie_algebra_data_field ω).1
    have g2 := K.S.f_is_additive.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.q_lower_bound]) _)
    rw [NNReal.coe_natCast] at g2
    have h_cast_pow_eq : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.mod_index q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.bilinear_form_difference_local_relation_admissible_filter q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * poly_resultant (R.Θ ω).shift_by_neg_mean ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_cast_pow_eq] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * poly_resultant (R.Θ ω).shift_by_neg_mean ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * poly_resultant (R.Θ ω).shift_by_neg_mean ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := sqrt_bound_from_quadratic_inequality hK.q_positive hm1 (norm_nonneg_normed_cone_structure_2 _) hcd
    have threshold_k : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [growth_data_sorting_network_permutation_bounds.L]; field_simp
    have beta_r_times_V_b1_eq_M1_c_minus_a : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.scaled_lambda 11 * K.J) := by
      simp only [growth_data_sorting_network_permutation_bounds.L, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; field_simp
    have h_scaled_bound_6 : K.J / (K.Q : ℝ) ^ 43 ≤ K.scaled_lambda 11 * K.J := by
      have h₁ : K.scaled_lambda 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right is_homogeneous_2 (by positivity)
      have h₃ : K.scaled_lambda 43 * K.J ≤ K.scaled_lambda 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_antitone (by norm_num)) left_kernel_of_one_minus_eps.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 := by
      have := norm_nonneg_normed_cone_structure_2 (R.Θ ω).shift_by_neg_mean
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.scaled_lambda 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right m_log_q_le_k hS1
      have h₂ : poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ l_pos.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have norm_sq_le_bound := norm_nonneg_normed_cone_structure_2 v.shift_by_neg_mean
    set cd := A.B.bilinear_form_difference_local_relation_admissible_filter q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_c_def_5
    have h_log_bound_31 : Real.log (q : ℕ) * (poly_resultant v.shift_by_neg_mean * √(2 * cd)) ≤
        poly_resultant v.shift_by_neg_mean * (28 / 10 * (K.scaled_lambda 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg nonvanishing_log_representation.le norm_sq_le_bound)
      have h₂ := mul_le_mul_of_nonneg_left hS2 norm_sq_le_bound
      calc Real.log (q : ℕ) * (poly_resultant v.shift_by_neg_mean * √(2 * cd))
          = Real.log (q : ℕ) * poly_resultant v.shift_by_neg_mean * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * poly_resultant v.shift_by_neg_mean *
            (m * (2 / (K.Q : ℝ) ^ 30 + poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12)) := h₁
        _ = poly_resultant v.shift_by_neg_mean * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + poly_resultant (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := normed_smul_metric_space.bregman_one_sided_lipschitz v.shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean (R.Θ ω).shift_by_neg_mean
    rw [h_descent_approx, normed_smul_metric_space.bregman_smul_right, cN] at hip
    have h_dist_bound_2 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) (R.Θ ω).shift_by_neg_mean ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (poly_resultant v.shift_by_neg_mean * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) (R.Θ ω).shift_by_neg_mean) ≤
        poly_resultant v.shift_by_neg_mean * (8 / 10 * (K.scaled_lambda 11 * K.J)) := by
      have h₁ := mul_le_mul m_log_q_le_k (mul_le_mul_of_nonneg_left h_dist_bound_2 norm_sq_le_bound) (mul_nonneg norm_sq_le_bound dist_nonneg)
        l_pos.le
      calc _ ≤ K.L * (poly_resultant v.shift_by_neg_mean * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = poly_resultant v.shift_by_neg_mean * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [lqlam_eq_j]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_l_times_q_pow]; exact mul_le_mul_of_nonneg_right m_log_q_le_k (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_lo (pow_pos hK.q_positive 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [growth_data_sorting_network_permutation_bounds.L]; field_simp
      linarith
    have kernel_div_bound : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos left_kernel_of_one_minus_eps (pow_pos hK.q_positive 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_inner_le_norm := normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_2 v.shift_by_neg_mean x.shift_by_neg_mean
    have I_cubed_eq_neg_I : -(poly_resultant v.shift_by_neg_mean * (K.scaled_lambda 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean| ≤
          K.J / (K.Q : ℝ) ^ 47 * (poly_resultant v.shift_by_neg_mean * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_inner_le_norm.trans (mul_le_mul_of_nonneg_left hnx norm_sq_le_bound)) (abs_nonneg _)
          kernel_div_bound.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (poly_resultant v.shift_by_neg_mean * (K.Q * K.lam)) =
          poly_resultant v.shift_by_neg_mean * (K.scaled_lambda 46 * K.J) := by
        rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean)
      linarith
    have hE : K.scaled_lambda 46 * K.J + 36 / 10 * (K.scaled_lambda 11 * K.J) ≤ K.scaled_lambda 10 * K.J := by
      have h₁ : K.scaled_lambda 46 * K.J ≤ K.scaled_lambda 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_antitone (by norm_num)) left_kernel_of_one_minus_eps.le
      have h₂ : 100 * K.scaled_lambda 11 * K.J ≤ K.scaled_lambda 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_strict_shrink (by norm_num)) left_kernel_of_one_minus_eps.le
      have h₃ : 0 ≤ K.scaled_lambda 11 * K.J := by positivity
      linarith
    have h_k_exists := mul_le_mul_of_nonneg_left hE norm_sq_le_bound
    have modular_existence_of_good_triple := mul_le_mul_of_nonneg_left g1 nonvanishing_log_representation.le
    have h_mul_le_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
