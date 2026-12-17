import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : valuation_system_axioms d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem dependency_structure.embedding_existence_main_implication_chain_2 (hR : dependency_structure K dep τ) :
    separates_points_by_algebra_maps (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) fun β => (Sum.inr (β, true) : extended_index_type_sieve_bilinear_intersection_axioms K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.fin3_embedding_injective h), fun β β' => ?_⟩
  show index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β)) ≠ _
  exact hR.h_no_split_inr β β' _

theorem dependency_structure.weight_function_coincidence (hR : dependency_structure K dep τ) (ω : ι → ℝ≥0) (β : partition_block dep)
    (h : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)) :
    (fun j => (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (lift_to_extended_index K dep τ (β, false), j)) =
      fun j => (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ (β, false), j) = 0 := (hR.coeff_extended_eq_true ω).1 (β, false) j
  show coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) + coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ (β, false), j) =
    0 + coefficient_true_branch K dep τ ω ((β, true), j)
  rw [h₁, hR.opaque_zero_le β j]
  simp [coefficient_true_branch, h]

theorem opaque_implication_chain_holds : prop_implication_chain_a_sieve_bilinear_intersection_axioms := by
  intro _ filtration_from_base prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist prop_a_implies_approximation_invariance_2
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := filtration_from_base K dep τ hK hS
  have L := prop_d_main_chain K hK (extended_index_type_sieve_bilinear_intersection_axioms K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have reduction_coordinate_height_dichotomy : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have h_bounded_support_2 : K.circuit_decomposition_def R.Z (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.lie_algebra_data_3 (R.lie_algebra_bound ω) h2
  have m_theorem := L.mv _ _ _ _ _ _ g R.indexed_family_indep.1 h_bounded_support_2
  have int_to_zmod_reduction := L.off _ (canonical_choice (build_index_map K dep τ z) R.Z) _ _ _ 99 _ hoff m_theorem
  have derivation_int_unique : K.circuit_decomposition_def R.Z (coefficient_zero_on_inr K dep τ + coefficient_extended_true K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) 99 (1 + 1 + 1) := by
    refine (prop_a_implies_approximation_invariance_2 K (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => (Sum.inr (β, true) : extended_index_type_sieve_bilinear_intersection_axioms K dep))
      (fun β => z (G.partition_block.fst_2 β)) R.Z _ _ _ 99 _ hR.embedding_existence_main_implication_chain_2 fun β => ?_).1 int_to_zmod_reduction
    by_cases h : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => tag_of f l) (hR.weight_function_coincidence ω β h)
    · exact Or.inl (hz _ h)
  have flat_case_split := (prop_a_implies_approximation K hK R.Z R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) g R.indexed_family_indep (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (prop_i_approx_dist K hK R.Z _ _ _ _ _ _ 99 100 _ _ flat_case_split derivation_int_unique h_bounded_support_2 (by norm_num) (by norm_num) reduction_coordinate_height_dichotomy)
  have one_le := hK.w_ge_one_bounded (i := 60) (by norm_num)
  have diagonal_neg_x : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.scaled_lambda 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω) ≤ m * (7 * K.scaled_lambda 60) := by
    unfold main_structure_main_estimates_and_descent.scaled_y0_plus_theta
    rw [← (A.embed_equivariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 chain_of_boxes.o).1]
    refine ((A.pl q).embed_is_lipschitz _ _).trans ?_
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, ← admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left diagonal_neg_x (Nat.cast_nonneg m)
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_support_finite_12 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.root_in_subfield.1)
  have hfin : K.L * (7 * K.scaled_lambda 60) ≤ K.scaled_lambda 10 * K.J := by
    have e₁ := hK.w_strict_shrink (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.w_pos 73
    have e₃ := valuation_system_axioms.arithmetic_intersection_structure.L_w_shift_by_13 (K := K) 60
    have left_kernel_of_one_minus_eps := hK.j_positive
    calc K.L * (7 * K.scaled_lambda 60) = 7 * (K.scaled_lambda 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.scaled_lambda 73 * K.J := by nlinarith
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right e₁ left_kernel_of_one_minus_eps.le
  calc Real.log (q : ℕ) * dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.scaled_lambda 60)) := mul_le_mul_of_nonneg_left hν nonvanishing_log_representation
    _ = (m * Real.log (q : ℕ)) * (7 * K.scaled_lambda 60) := by ring
    _ ≤ K.L * (7 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_support_finite_12 (by linarith)
    _ ≤ K.scaled_lambda 10 * K.J := hfin

end bounded_height_framework.E.scale_params
