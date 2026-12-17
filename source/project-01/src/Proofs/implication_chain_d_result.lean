import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)

theorem opaque_implication_chain_main : implication_chain_a_sieve_bilinear_intersection_axioms := by
  intro _ filtration_from_base weight_bound_from_filtration key_implies_structure_holds prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist
  intro A d n ι _ _ K dep τ a hK hS N s t y hN hst hrp
  have cl_plus_aj_bound := a.modified_energy_functional N s t y hN hst hrp
  have hmid : K.approx_condition_D y := (key_implies_structure_holds K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_total_coeff := (prop_d_main_chain K hK (dimension_parameters dep)).scaled_level_bound_from_approximation a.F _ y _ 10 (K.Q ^ 10) hrp
  have uniform_approx : ultraproduct_transfer_framework.algebraic_element_condition K.S a.F y (N * K.scaled_lambda 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_total_coeff
    exact h_total_coeff
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have left_kernel_of_one_minus_eps := hK.j_positive
  have is_homogeneous_5 := hK.lam_ge_one_parameter_bounds_inequalities
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := hK.w_pos 10
  have h_k_pos_2 := hK.w_pos 40
  have h_antitone_le := hK.w_pos 50
  have he0 : 0 ≤ (N : ℝ) * K.scaled_lambda 50 := mul_nonneg (Nat.cast_nonneg N) h_antitone_le.le
  have htop := a.top y (N * K.scaled_lambda 50) hmid he0 uniform_approx
  unfold dual_weighted_def at htop
  have weighted_monomial_function := (prop_a_implies_approximation K hK a.F a.F a.canonical_lift_to_function 1 a.indexed_family_indep (fun α => (a.size α).2)
    (filtration_from_base K dep τ hK hS).card.2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_q_pow_i_le_q_pow_j_nat (show 10 <        59 by norm_num)
  have h_red := (prop_i_approx_dist K hK a.F _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) weighted_monomial_function hrp hrp le_rfl le_rfl hc).2.2.1
  have hX : hermitian_norm y.shift_by_neg_mean ≤ N * (9 / 10 * K.Q * K.lam) + N * K.scaled_lambda 50 := by
    have hw := ((weight_bound_from_filtration K dep τ hK hS).weight_bound_4 N s t hst).1
    have := (abs_le.1 h_red).2
    linarith
  have hQe : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.w_recurrence 9
  have q_pow_scaled_lambda : (K.Q : ℝ) ^ 11 * K.scaled_lambda 50 = K.scaled_lambda 39 := hK.w_power_shift (by norm_num)
  have scaled_lambda_le_2 : K.scaled_lambda 50 ≤ K.lam := by
    have := hK.w_antitone (show 0 ≤ 50 by norm_num)
    rwa [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at this
  have weight_bound_via_dp_holds := hK.w_strict_shrink (show 9 < 10 by norm_num)
  have strict_shrink := hK.w_strict_shrink (show 9 < 39 by norm_num)
  have h_strict_shrink := hK.w_strict_shrink (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) left_kernel_of_one_minus_eps.le) (zero_le_one.trans is_homogeneous_5)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 is_homogeneous_5
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 left_kernel_of_one_minus_eps.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.scaled_lambda 10 * K.J * hermitian_norm y.shift_by_neg_mean ≤ K.scaled_lambda 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.scaled_lambda 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.le left_kernel_of_one_minus_eps.le)
  have a2 : K.scaled_lambda 10 * K.J * (N * K.scaled_lambda 50) ≤ K.scaled_lambda 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.scaled_lambda 10 * K.J * (N * K.scaled_lambda 50) = (K.scaled_lambda 10 * K.J * N) * K.scaled_lambda 50 := by ring
      _ ≤ (K.scaled_lambda 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left scaled_lambda_le_2 (mul_nonneg (mul_nonneg frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.le left_kernel_of_one_minus_eps.le) (Nat.cast_nonneg N))
      _ = K.scaled_lambda 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.scaled_lambda 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.scaled_lambda 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a_le_t_minus_invR_times_J_with_Q : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.scaled_lambda 50) = K.scaled_lambda 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← q_pow_scaled_lambda]; ring
  have iterated_double_bound_ackermann_five : K.scaled_lambda 40 * K.J ≤ K.scaled_lambda 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 h_k_pos_2.le
  have nine_le_witness := mul_le_mul_of_nonneg_right weight_bound_via_dp_holds hP0
  have h_mul_le_mul_14 := mul_le_mul_of_nonneg_right strict_shrink hP0
  have h_mul_le_12 := mul_le_mul_of_nonneg_right h_strict_shrink hP0
  have implies_nine_le := mul_nonneg (hK.w_pos 9).le hP0
  linarith
