import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem dependency_structure.injection_from_false_to_sum_inr (hR : dependency_structure K dep τ) :
    good_element_structure_valuation_integral_closure_convergence (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) fun β => (Sum.inr (β, true) : separating_model_data K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.fin3_embedding_injective h), fun β β' => ?_⟩
  show enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) ≠ _
  exact hR.h_no_split_inr β β' _

theorem dependency_structure.weight_function_coincidence (hR : dependency_structure K dep τ) (ω : ι → ℝ≥0) (β : partition_block dep)
    (h : ω (G.partition_block.b_matrix_equality_from_gamma β) = τ (G.partition_block.b_matrix_equality_from_gamma β)) :
    (fun j => (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (lift_to_extended_index K dep τ (β, false), j)) =
      fun j => (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ (β, false), j) = 0 := (hR.coeff_extended_eq_true ω).1 (β, false) j
  show coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) + coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ (β, false), j) =
    0 + coefficient_true_branch K dep τ ω ((β, true), j)
  rw [h₁, hR.opaque_zero_le β j]
  simp [coefficient_true_branch, h]

theorem structural_property_holds : prop_implication_chain_a_sieve_bilinear_intersection_axioms := by
  intro _ filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_a_implies_approximation_invariance_2
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := filtration_from_base K dep τ hK hS
  have L := prop_d_main_chain K hK (separating_model_data K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have reduction_coordinate_height_dichotomy : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have h_bounded_support : K.lie_algebra_data R.Z (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.lie_algebra_data_4 (R.lie_algebra_bound ω) h2
  have t_is_divisible_by_p := L.mv _ _ _ _ _ _ g R.indexed_family_indep.1 h_bounded_support
  have real_span_lie := L.off _ (primrec_fst_of_tuple (build_index_map K dep τ z) R.Z) _ _ _ 99 _ hoff t_is_divisible_by_p
  have matrix_int_to_zmod : K.lie_algebra_data R.Z (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 99 (1 + 1 + 1) := by
    refine (prop_a_implies_approximation_invariance_2 K (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => (Sum.inr (β, true) : separating_model_data K dep))
      (fun β => z (G.partition_block.b_matrix_equality_from_gamma β)) R.Z _ _ _ 99 _ hR.injection_from_false_to_sum_inr fun β => ?_).1 real_span_lie
    by_cases h : ω (G.partition_block.b_matrix_equality_from_gamma β) = τ (G.partition_block.b_matrix_equality_from_gamma β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => tag_of f l) (hR.weight_function_coincidence ω β h)
    · exact Or.inl (hz _ h)
  have height_bind_le := (prop_a_implies_approximation K hK R.Z R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) g R.indexed_family_indep (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (prop_i_approx_dist K hK R.Z _ _ _ _ _ _ 99 100 _ _ height_bind_le matrix_int_to_zmod h_bounded_support (by norm_num) (by norm_num) reduction_coordinate_height_dichotomy)
  have one_le := hK.w_ge_one_bounded (i := 60) (by norm_num)
  have diagonal_neg_3 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.scaled_lambda 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω) ≤ m * (7 * K.scaled_lambda 60) := by
    unfold main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0_plus_theta
    rw [← (A.and_b_equivariance q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 chain_of_boxes.o).1]
    refine ((A.pl q).is_lipschitz_continuous_lub_embedding _ _).trans ?_
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left diagonal_neg_3 (Nat.cast_nonneg m)
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_6 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.span_inclusion.1)
  have hfin : K.L * (7 * K.scaled_lambda 60) ≤ K.scaled_lambda 10 * K.J := by
    have e₁ := hK.w_strict_shrink (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.w_pos 73
    have e₃ := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 (K := K) 60
    have left_kernel_of_one_minus_eps := hK.j_positive
    calc K.L * (7 * K.scaled_lambda 60) = 7 * (K.scaled_lambda 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.scaled_lambda 73 * K.J := by nlinarith
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right e₁ left_kernel_of_one_minus_eps.le
  calc Real.log (q : ℕ) * dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.scaled_lambda 60)) := mul_le_mul_of_nonneg_left hν nonvanishing_log_representation
    _ = (m * Real.log (q : ℕ)) * (7 * K.scaled_lambda 60) := by ring
    _ ≤ K.L * (7 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_support_finite_6 (by linarith)
    _ ≤ K.scaled_lambda 10 * K.J := hfin

end bounded_height_framework.E.sieve_parameter_context
