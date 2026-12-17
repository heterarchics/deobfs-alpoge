import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

theorem implication_chain_proposition_e : implication_chain_e_main_implication_chain_2 := by
  intro trivial_opaque_structure_instance step_property_witness_weighted_valuation valuation_subalgebra_mul_closed A d n ι _ _ K dep τ a hK _ w x b hx h_red hD
  have diophantine_approximation_property_matrix_quadratic_form_bounds := step_property_witness_weighted_valuation K hK
  have basis_diagonalization := valuation_subalgebra_mul_closed K hK (dimension_parameters dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_approx_monotone, hComp⟩ := trivial_opaque_structure_instance.lift_to_QD
  obtain ⟨h_measure_bound_3, hL2, h_pow_pos_4, h_ceil_bound⟩ := hK.ceil_4_bounds_parameter_bounds_inequalities
  set L : ℕ := ⌈K.scaled_lambda 4⌉₊
  have hx1 : K.good_sequence_condition_witness_weighted_valuation 1 x := hx.1
  obtain ⟨hfin, almost_every, rep_zero_witness⟩ := hx1
  obtain ⟨hrf, lead_neq_r, ball_in_set, hrn, -, c, hc1, norm_inv_two_complex_le_one, h_k_g_snd⟩ :=
    trivial_opaque_structure_instance.exact.height_decrease_and_nor_bound_conclusion A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.atom_2 hfin almost_every h_pow_pos_4
  set r := measure_minkowski_constructions.parameter_conditions.lower_step_map ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have norm_inv_two_real_le_one : K.good_sequence_condition_witness_weighted_valuation 2 r := by
    unfold growth_data_sorting_network_permutation_bounds.good_sequence_condition_witness_weighted_valuation
    refine ⟨hrf, lead_neq_r.mono (by omega), ?_⟩
    have h0 := hK.D0_pos
    push_cast at rep_zero_witness ⊢
    linarith
  have q_pow_ten_ge_two : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have h_card_bound_5 : K.approx_condition_D r := diophantine_approximation_property_matrix_quadratic_form_bounds.mid 2 r norm_inv_two_real_le_one q_pow_ten_ge_two
  have h_scaled_bound_3 := basis_diagonalization.scaled_level_bound_from_approximation a.F w x (K.scaled_lambda 60) 100 1 hx
  have h_cone_extension := hComp K.S a.F x (K.scaled_lambda 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (parameter_conditions.clamp_below ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (parameter_conditions.clamp_below_monotone _ _) (parameter_conditions.clamp_below_is_lipschitz _ _) h_scaled_bound_3
  have hπ := hK.normalized_squared_norm.1
  have hμ := hK.lattice_mu_nonneg
  have aeval_ne_zero_4 := hK.q_pow_ge_one 10
  have h_approx_7 : ultraproduct_transfer_framework.uniform_independent_approximation K.S a.F r (K.scaled_lambda 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    h_approx_monotone K.S a.F r _ _ _ _ _ _ h_cone_extension le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.scaled_lambda 60) h_card_bound_5 (hK.w_pos 60).le h_approx_7
  have left_kernel_of_one_minus_eps := hK.j_positive
  have is_homogeneous_4 := hK.lam_ge_one_parameter_bounds_inequalities
  have h_compat_2 : 0 ≤ K.lam * K.J := by positivity
  have bilinear_vanishing_main_implication : (K.Q : ℝ) * K.scaled_lambda 10 = K.scaled_lambda 9 := hK.w_recurrence 9
  have h_power_shift_3 : (K.Q : ℝ) ^ 11 * K.scaled_lambda 60 = K.scaled_lambda 49 := hK.w_power_shift (a := 11) (i := 49) (j := 60) rfl
  have opaque_ten_hypothesis_implication_chain : K.scaled_lambda 4 * K.scaled_lambda 4 = K.scaled_lambda 8 * K.lam := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_product_formula (K := K) 4 4
  have poly_bound_theta_40 := hK.w_strict_shrink (i := 9) (j := 40) (by norm_num)
  have h_strict_shrink_2 := hK.w_strict_shrink (i := 9) (j := 49) (by norm_num)
  have pair_descent := hK.w_strict_shrink (i := 8) (j := 9) (by norm_num)
  have pow_four_le_two_pow := hK.w_pos 4
  have h_w_pos_2 := hK.w_pos 10
  have hk_w_pos := hK.w_pos 40
  have t1 : K.scaled_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.scaled_lambda 9 * (K.lam * K.J) := by
    calc K.scaled_lambda 10 * K.J * norm_from_origin r.shift_by_neg_mean ≤ K.scaled_lambda 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_red) (by positivity)
      _ = (K.Q * K.scaled_lambda 10) * (K.lam * K.J) := by ring
      _ = K.scaled_lambda 9 * (K.lam * K.J) := by rw [bilinear_vanishing_main_implication]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.scaled_lambda 60 = K.scaled_lambda 49 * (K.lam * K.J) := by
    rw [← h_power_shift_3]; ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : K.scaled_lambda 40 * K.J ≤ K.scaled_lambda 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left is_homogeneous_4 (mul_nonneg hk_w_pos.le left_kernel_of_one_minus_eps.le)
    nlinarith
  have symplectic_action_implies_matrix_en : K.scaled_lambda 49 * (K.lam * K.J) + K.scaled_lambda 40 * (K.lam * K.J) ≤ K.scaled_lambda 9 * (K.lam * K.J) :=
    by nlinarith
  have height_decrease_and_nor_bound_conclusion : 4 * (K.scaled_lambda 9 * (K.lam * K.J)) ≤ K.scaled_lambda 8 * (K.lam * K.J) := by nlinarith
  have sieve_error_bound_3 : -dual_weighted_def d a.q a.Λ r + dual_weighted_def d a.q a.Λ x ≤ K.scaled_lambda 8 * (K.lam * K.J) := by
    have hD' : dual_weighted_def d a.q a.Λ x ≤ 2 * (K.scaled_lambda 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast norm_inv_two_complex_le_one
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have h_l_pos_2 : (0 : ℝ) < L := by exact_mod_cast h_pow_pos_4
    have h1 : (L : ℝ) * product_over_j d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.scaled_lambda 4 * K.J)) := mul_lt_mul_of_pos_left hlt h_l_pos_2
    have h2 : (L : ℝ) * (-(K.scaled_lambda 4 * K.J)) ≤ K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_measure_bound_3 (by nlinarith)
    have h3 : K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) = -(K.scaled_lambda 8 * (K.lam * K.J)) := by
      rw [show K.scaled_lambda 4 * (-(K.scaled_lambda 4 * K.J)) = -((K.scaled_lambda 4 * K.scaled_lambda 4) * K.J) by ring, opaque_ten_hypothesis_implication_chain]; ring
    linarith

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
