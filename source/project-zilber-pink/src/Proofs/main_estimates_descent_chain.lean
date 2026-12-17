import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.joint_measure_shifts
import Proofs.lattice_valuation_measure
import Proofs.normed_cone_structure
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block seminorm_structure)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem lattice_addition_compat {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) :
    u.is_rat_of ⊞₂ v.is_rat_of = (u ⊞₂ v).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem norm_add_smul_bound {A : masking_structure} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    p_adic_norm_formula (y ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ p_adic_norm_formula y.is_rat_of + k := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have h₁ : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T) ≤ 1 := by
    have h₂ := (step_function_structure_entropy_decomposition_determinant.val_le_diameter T).trans_eq hm
    rw [← step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val] at h₂
    nlinarith [norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv T)]
  have h₃ := (step_function_structure_entropy_decomposition_determinant.le_R hm (step_function_structure_entropy_decomposition_determinant.lift_equiv T)).trans h₁
  rw [← lattice_addition_compat, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  have h₄ : p_adic_norm_formula (y.is_rat_of ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of) ≤
      p_adic_norm_formula y.is_rat_of + p_adic_norm_formula ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of) := by
    simpa [normed_smul_metric_space.p_adic_norm_formula] using normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra y.is_rat_of ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of) 0 0
  rw [norm_smul_nnreal, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem key_polynomial_inequality_bound {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (k iterate_99 ny : ℝ)
    (hk₁ : K.scaled_lambda 4 ≤ k) (hk₂ : k ≤ 2 * K.scaled_lambda 4) (hnx : iterate_99 ≤ K.Q * K.lam) (hny : ny ≤ iterate_99 + k) :
    K.scaled_lambda 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.scaled_lambda 60 + k / (K.Q : ℝ) ^ 15 + K.S.transpose_2) + K.scaled_lambda 40 +
      2 * K.scaled_lambda 9 * K.lam + k ^ 2 / 2 + K.scaled_lambda 10 * (2 * iterate_99 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.scaled_lambda 3 := by
  have is_homogeneous_2 := hK.lam_pos_parameter_bounds_inequalities
  have transition_matrix_existence : 0 ≤ k := (hK.w_pos 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 60 = K.scaled_lambda 49 := hK.w_power_shift rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 19 = K.scaled_lambda 8 := hK.w_power_shift rfl
  have g_inverse_lipschitz : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.scaled_lambda 19 := by
    rw [div_le_iff₀ (hK.q_pow_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.scaled_lambda 19 = K.scaled_lambda 4 := hK.w_power_shift rfl
    linarith
  have eventually_property_c_at_top : K.lam * K.S.transpose_2 ≤ K.scaled_lambda 60 :=
    calc K.lam * K.S.transpose_2 ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 is_homogeneous_2.le
      _ = K.scaled_lambda 60 := by rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; ring
  have f1 := mul_le_mul_of_nonneg_left g_inverse_lipschitz (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left eventually_property_c_at_top (hK.q_pow_pos 11).le
  have l_fixes_vector_c : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.scaled_lambda 19) = 2 * K.lam * K.scaled_lambda 8 := by rw [← e2]; ring
  have bracket_mul_vec_commute_phi : (K.Q : ℝ) ^ 11 * K.lam * (K.scaled_lambda 60 + k / (K.Q : ℝ) ^ 15 + K.S.transpose_2) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.scaled_lambda 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.transpose_2) := by ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := (hK.w_pos 10).le
  have a1 := mul_le_mul_of_nonneg_left hny frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have a2 := mul_le_mul_of_nonneg_left hnx frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have h_recurrence_step : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.w_recurrence 9
  have a3 : K.scaled_lambda 10 * (K.Q * K.lam) = K.scaled_lambda 9 * K.lam := by rw [← h_recurrence_step]; ring
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left hk₂ transition_matrix_existence
  have bound_iterated : 1 / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 60 := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; gcongr; exact hK.lam_ge_one_parameter_bounds_inequalities
  have c1 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 3 < 4 by norm_num)) transition_matrix_existence
  have c2 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 3 < 10 by norm_num)) transition_matrix_existence
  have abs_le_one_cases := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 8 < 9 by norm_num)) is_homogeneous_2.le
  have main_result_step_three := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 7 < 8 by norm_num)) is_homogeneous_2.le
  have linear_bound_coefficient := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 7 < 49 by norm_num)) is_homogeneous_2.le
  have main_result_final := hK.w_strict_shrink (show 7 < 40 by norm_num)
  have main_classification_result := hK.w_strict_shrink (show 7 < 49 by norm_num)
  have secondary_classification_result := hK.w_strict_shrink (show 7 < 60 by norm_num)
  have combined_symplectic_specialization_result : K.scaled_lambda 7 ≤ K.lam * K.scaled_lambda 7 := le_mul_of_one_le_left (hK.w_pos 7).le hK.lam_ge_one_parameter_bounds_inequalities
  have p1 : K.scaled_lambda 4 * K.scaled_lambda 3 = K.scaled_lambda 7 * K.lam := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_product_formula 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.w_pos 3).le
  have weight_bound_via_dp_holds : 0 ≤ K.lam * K.scaled_lambda 7 := mul_nonneg is_homogeneous_2.le (hK.w_pos 7).le
  rw [bracket_mul_vec_commute_phi, e1]
  linarith

theorem prop_implication_chain_l_main_estimates_and_descent : implication_chain_l_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_68 hMk h_intro_var_66 h_tau_3 h_dep_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp intro_2 hx log_height_upper_bound_height_bounds_and_monotonicity
  have hM := hMk K hK
  have hR := h_intro_var_66 K hK a.F (K.row_at_label (seminorm_structure dep))
  have sl_condition := h_intro_var_68 K.S a.F
  obtain ⟨-, hrp, -, hnx, rep_zero_witness⟩ := V.rep 0 (fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.partition_block.b_matrix_equality_from_gamma β))
  generalize V.x 0 (fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)) = y at hrp hnx rep_zero_witness hfin ⊢
  obtain ⟨height_bound_witness, height_bound_result_2, h_log_height_bound⟩ := h_tau_3 a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  generalize x.eval V.val = T at height_bound_witness height_bound_result_2 h_log_height_bound ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_ceil_bound_5⟩ := hK.ceil_4_bounds_parameter_bounds_inequalities
  generalize ⌈K.scaled_lambda 4⌉₊ = k at hk₁ hk₂ hk₀ h_ceil_bound_5
  have aeval_ne_zero_3 : 1 ≤ K.Q ^ 10 := hK.q_pow_ge_one_nat 10
  have good_seq_witness : K.good_sequence_condition_witness_weighted_valuation 1 y := hrp.1
  have diag_conjugator_low_eigenvalue : K.S.main_arithmetic_geometry_results y := hM.main_implication_11 _ (hM.mid 1 y good_seq_witness aeval_ne_zero_3)
  have hind := hM.ind k T y height_bound_witness height_bound_result_2 h_ceil_bound_5 good_seq_witness
  have h_main_arith_2 : K.S.main_arithmetic_geometry_results ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv T) := hM.main_implication_11 _ hind.1
  have h_lie_algebra_data : K.lie_algebra_data a.F (K.row_at_label (seminorm_structure dep)) (G.wt dep 0 fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)) y (K.scaled_lambda 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.w_antitone (by norm_num : 50 ≤ 60)) (by norm_num) aeval_ne_zero_3
  obtain ⟨hdist, hb⟩ := intro_2 y h_lie_algebra_data
  have hπ : 0 ≤ K.π := hK.normalized_squared_norm.1.le
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have h_mono_scaled := sl_condition.mono y _ _ _ (K.scaled_lambda 60) (10 * K.π) K.μ (hR.scaled_level_bound_from_approximation _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have mono_applied := sl_condition.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_log_height_bound k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.sieve_constant ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.hundred_q_pow_i_le_q_pow_j (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.q_pow_ge_one 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.q_pow_ge_one 20) hK.sieve_constant.1
    linarith [hK.sieve_constant.2.1]
  have h_approx_cond_3 := sl_condition.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (sl_condition.box y _ _ _ _ _ _ h_mono_scaled mono_applied diag_conjugator_low_eigenvalue h_main_arith_2) le_rfl le_rfl hm
  have he0 : 0 ≤ K.scaled_lambda 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.transpose_2 :=
    add_nonneg (add_nonneg (hK.w_pos 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 h_approx_cond_3
  have h_k_le_d : k ≤ K.S.cubic_rational_function_identity :=
    h_ceil_bound_5.trans ((Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 200)).trans hK.low.1)
  have select_local_pick_structure := h_dep_2 K.S.c₀ K.J (K.scaled_lambda 10) _ _ a.q a.Λ p y T K.S.cubic_rational_function_identity k K.S.f_prime_additive.twist K.S.one_le h_k_le_d hfin
    diag_conjugator_low_eigenvalue.2.1 height_bound_witness a.atom_2 hp hK.j_positive.le (hK.w_pos 10).le hdist (hb y) htop rep_zero_witness
  have hC : K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) * Real.log (2 * K.S.cubic_rational_function_identity) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.cubic_rational_function_identity := by exact_mod_cast K.S.one_le
    have nonvanishing_log_representation : Real.log (2 * K.S.cubic_rational_function_identity) ≤ 2 * K.S.cubic_rational_function_identity :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) * Real.log (2 * K.S.cubic_rational_function_identity) ≤ K.S.c₀ * K.S.cubic_rational_function_identity * (2 * K.S.cubic_rational_function_identity) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg K.S.f_prime_additive.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.entropy_bound_m
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (key_polynomial_inequality_bound hK k _ _ hk₁ hk₂ hnx
    (norm_add_smul_bound y T k)) hK.j_positive.le
  have h_k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ h_k_pos
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
