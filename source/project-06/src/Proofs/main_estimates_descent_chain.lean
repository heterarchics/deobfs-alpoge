import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.orthogonal_pair_projection
import Proofs.step_function_structure
import Proofs.shift_measure_integrability
import Proofs.lattice_val_measure
import Proofs.normed_cone_structure_laws
import Proofs.sup_convolution_lattice
import Proofs.step_function_construction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem lattice_addition_compat {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) :
    u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem norm_add_smul_bound {A : masking_structure} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    poly_resultant (y ⊞₂ (k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ≤ poly_resultant y.shift_by_neg_mean + k := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have h₁ : poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ≤ 1 := by
    have h₂ := (step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm
    rw [← step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val] at h₂
    nlinarith [norm_nonneg_normed_cone_structure_2 (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)]
  have h₃ := (step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)).trans h₁
  rw [← lattice_addition_compat, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have h₄ : poly_resultant (y.shift_by_neg_mean ⊞₂ (k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean) ≤
      poly_resultant y.shift_by_neg_mean + poly_resultant ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean) := by
    simpa [normed_smul_metric_space.poly_resultant] using normed_smul_metric_space.shift_isometry y.shift_by_neg_mean ((k : ℝ≥0) • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean) 0 0
  rw [norm_smul_normed_cone_structure, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem key_polynomial_inequality_bound {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (k iterate_99 ny : ℝ)
    (hk₁ : K.scaled_lambda 4 ≤ k) (hk₂ : k ≤ 2 * K.scaled_lambda 4) (hnx : iterate_99 ≤ K.Q * K.lam) (hny : ny ≤ iterate_99 + k) :
    K.scaled_lambda 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.scaled_lambda 60 + k / (K.Q : ℝ) ^ 15 + K.S.sqrt_eight_lambda_eta) + K.scaled_lambda 40 +
      2 * K.scaled_lambda 9 * K.lam + k ^ 2 / 2 + K.scaled_lambda 10 * (2 * iterate_99 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.scaled_lambda 3 := by
  have is_homogeneous_2 := hK.lam_pos_parameter_bounds_inequalities
  have transition_matrix_existence : 0 ≤ k := (hK.w_pos 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 60 = K.scaled_lambda 49 := hK.w_power_shift rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 19 = K.scaled_lambda 8 := hK.w_power_shift rfl
  have eval_rename_sum_inr_eq_aeval_map : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.scaled_lambda 19 := by
    rw [div_le_iff₀ (hK.q_pow_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.scaled_lambda 19 = K.scaled_lambda 4 := hK.w_power_shift rfl
    linarith
  have bounded_rational_projection_from_linear_map : K.lam * K.S.sqrt_eight_lambda_eta ≤ K.scaled_lambda 60 :=
    calc K.lam * K.S.sqrt_eight_lambda_eta ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 is_homogeneous_2.le
      _ = K.scaled_lambda 60 := by rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; ring
  have f1 := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left bounded_rational_projection_from_linear_map (hK.q_pow_pos 11).le
  have parametric_hypotheses_imply_cardinality_bound : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.scaled_lambda 19) = 2 * K.lam * K.scaled_lambda 8 := by rw [← e2]; ring
  have pair_four_eq_and : (K.Q : ℝ) ^ 11 * K.lam * (K.scaled_lambda 60 + k / (K.Q : ℝ) ^ 15 + K.S.sqrt_eight_lambda_eta) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.scaled_lambda 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.sqrt_eight_lambda_eta) := by ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := (hK.w_pos 10).le
  have a1 := mul_le_mul_of_nonneg_left hny frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have a2 := mul_le_mul_of_nonneg_left hnx frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  have h_recurrence_step : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.w_recurrence 9
  have a3 : K.scaled_lambda 10 * (K.Q * K.lam) = K.scaled_lambda 9 * K.lam := by rw [← h_recurrence_step]; ring
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left hk₂ transition_matrix_existence
  have exponential_size_bound : 1 / (K.Q : ℝ) ^ 60 ≤ K.scaled_lambda 60 := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]; gcongr; exact hK.lam_ge_one_parameter_bounds_inequalities
  have c1 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 3 < 4 by norm_num)) transition_matrix_existence
  have c2 := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 3 < 10 by norm_num)) transition_matrix_existence
  have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 8 < 9 by norm_num)) is_homogeneous_2.le
  have four_element_fin_vector := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 7 < 8 by norm_num)) is_homogeneous_2.le
  have shifted_cl_index := mul_le_mul_of_nonneg_left (hK.w_strict_shrink (show 7 < 49 by norm_num)) is_homogeneous_2.le
  have main_result_89 := hK.w_strict_shrink (show 7 < 40 by norm_num)
  have main_classification_result := hK.w_strict_shrink (show 7 < 49 by norm_num)
  have secondary_classification_result := hK.w_strict_shrink (show 7 < 60 by norm_num)
  have combined_symplectic_specialization_result : K.scaled_lambda 7 ≤ K.lam * K.scaled_lambda 7 := le_mul_of_one_le_left (hK.w_pos 7).le hK.lam_ge_one_parameter_bounds_inequalities
  have p1 : K.scaled_lambda 4 * K.scaled_lambda 3 = K.scaled_lambda 7 * K.lam := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_product_formula 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.w_pos 3).le
  have weight_bound_via_dp_holds : 0 ≤ K.lam * K.scaled_lambda 7 := mul_nonneg is_homogeneous_2.le (hK.w_pos 7).le
  rw [pair_four_eq_and, e1]
  linarith

theorem prop_implication_chain_l_main_estimates_and_descent : implication_chain_l_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_36 hMk h_intro_var_34 h_tau_2 h_dep_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp intro_2 hx log_height_upper_bound_height_bounds_and_monotonicity
  have hM := hMk K hK
  have hR := h_intro_var_34 K hK a.F (K.row_at_label (almost_commutes_with_matrix dep))
  have sl_condition := h_intro_var_36 K.S a.F
  obtain ⟨-, hrp, -, hnx, rep_zero_witness⟩ := V.rep 0 (fun β => ω (G.partition_block.fst_2 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.partition_block.fst_2 β))
  generalize V.x 0 (fun β => ω (G.partition_block.fst_2 β)) = y at hrp hnx rep_zero_witness hfin ⊢
  obtain ⟨height_bound_witness, height_bound_result, h_log_height_bound_2⟩ := h_tau_2 a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  generalize x.eval V.val = T at height_bound_witness height_bound_result h_log_height_bound_2 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_ceil_bound_4⟩ := hK.ceil_4_bounds_parameter_bounds_inequalities
  generalize ⌈K.scaled_lambda 4⌉₊ = k at hk₁ hk₂ hk₀ h_ceil_bound_4
  have aeval_ne_zero_2 : 1 ≤ K.Q ^ 10 := hK.q_pow_ge_one_nat 10
  have good_seq_witness : K.good_sequence_condition_witness_weighted_valuation 1 y := hrp.1
  have ideal_restriction_norm_bound : K.S.main_arithmetic_geometry_results y := hM.main_implication_2 _ (hM.mid 1 y good_seq_witness aeval_ne_zero_2)
  have hind := hM.ind k T y height_bound_witness height_bound_result h_ceil_bound_4 good_seq_witness
  have h_main_arith_2 : K.S.main_arithmetic_geometry_results ((k : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) := hM.main_implication_2 _ hind.1
  have h_lie_algebra_data : K.circuit_decomposition_def a.F (K.row_at_label (almost_commutes_with_matrix dep)) (G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) y (K.scaled_lambda 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.w_antitone (by norm_num : 50 ≤ 60)) (by norm_num) aeval_ne_zero_2
  obtain ⟨hdist, hb⟩ := intro_2 y h_lie_algebra_data
  have hπ : 0 ≤ K.π := hK.normalized_squared_norm.1.le
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have h_mono_scaled := sl_condition.mono y _ _ _ (K.scaled_lambda 60) (10 * K.π) K.μ (hR.scaled_level_bound_from_approximation _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have mono_applied := sl_condition.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_log_height_bound_2 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.sieve_constant ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.hundred_q_pow_i_le_q_pow_j (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.q_pow_ge_one 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.q_pow_ge_one 20) hK.sieve_constant.1
    linarith [hK.sieve_constant.2.1]
  have h_approx_cond_2 := sl_condition.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (sl_condition.box y _ _ _ _ _ _ h_mono_scaled mono_applied ideal_restriction_norm_bound h_main_arith_2) le_rfl le_rfl hm
  have he0 : 0 ≤ K.scaled_lambda 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.sqrt_eight_lambda_eta :=
    add_nonneg (add_nonneg (hK.w_pos 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 h_approx_cond_2
  have h_k_le_d : k ≤ K.S.quadratic_fourier_condition :=
    h_ceil_bound_4.trans ((Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 200)).trans hK.low.1)
  have select_local_pick_structure := h_dep_2 K.S.c₀ K.J (K.scaled_lambda 10) _ _ a.q a.Λ p y T K.S.quadratic_fourier_condition k K.S.f_is_additive.twist K.S.one_le h_k_le_d hfin
    ideal_restriction_norm_bound.2.1 height_bound_witness a.atom_2 hp hK.j_positive.le (hK.w_pos 10).le hdist (hb y) htop rep_zero_witness
  have hC : K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) * Real.log (2 * K.S.quadratic_fourier_condition) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.quadratic_fourier_condition := by exact_mod_cast K.S.one_le
    have nonvanishing_log_representation : Real.log (2 * K.S.quadratic_fourier_condition) ≤ 2 * K.S.quadratic_fourier_condition :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) * Real.log (2 * K.S.quadratic_fourier_condition) ≤ K.S.c₀ * K.S.quadratic_fourier_condition * (2 * K.S.quadratic_fourier_condition) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg K.S.f_is_additive.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.quadratic_fourier_condition : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.entropy_bound_m
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (key_polynomial_inequality_bound hK k _ _ hk₁ hk₂ hnx
    (norm_add_smul_bound y T k)) hK.j_positive.le
  have h_k_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ h_k_pos
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
