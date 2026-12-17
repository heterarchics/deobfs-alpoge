import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

theorem prop_i_chain_implication_holds : prop_i_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance h_dep_3 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, alt_path_symplectic, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_nm, hNM, -, -, destructured_hyp, -, -⟩ :=
    trivial_opaque_structure_instance.rep
  have hL := h_dep_3 K hK
  have hπ := hK.normalized_squared_norm.1
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have h_sieve_inequality := hK.sieve_constant.2.1
  have h_sieve_constant := hK.sieve_constant.1
  have h_mul_nonneg_3 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have nonneg_product : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have h_sqrt_nonneg_2 : 0 ≤ K.S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
  have transpose_bound := hK.measurable_matrix_transpose_bound_by_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_q_pow_i_le_q_pow_j (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.q_pow_ge_one 59
    push_cast at h₁
    linarith
  have sieve_card_bound : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.sieve_constant < K.S.W.card := by
    refine hK.x_lt_card ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.sieve_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_card_positive : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ sieve_card_bound
    linarith
  have h_card_pos : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ sieve_card_bound
    linarith
  have h_q_plus_one_bound : 1 ≤ K.Q := le_trans (by norm_num) hK.q_lower_bound
  have c_le_pow : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)))
  have h_le_pow_60 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)))
  have ideal_restriction_norm_bound := hL.low c y hy.1 c_le_pow
  have low_bound_apply := hL.low c' y' hy'.1 h_le_pow_60
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : multiplicative_homomorphism_structure K.S Z a y e (10 * K.π) (c * K.μ) :=
    alt_path_symplectic K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : multiplicative_homomorphism_structure K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    alt_path_symplectic K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := h_nm K.S Z a b y y' e e' _ _ _ _ r r' ideal_restriction_norm_bound low_bound_apply hF sieve_card_bound
  have hN := hNM K.S Z a y e _ _ _ r hF h_card_positive
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF h_card_pos
  have hI := destructured_hyp K.S Z a b y y' e e' _ _ _ _ r r' ideal_restriction_norm_bound low_bound_apply hF sieve_card_bound
  have coroot_commutes_with_other_e : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : hermitian_norm y ≤ gt_implies_trivial_gt K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * hermitian_norm y ≤ e' * (gt_implies_trivial_gt K.S a 0 + e) := mul_le_mul_of_nonneg_left hny coroot_commutes_with_other_e
    have h₂ : K.S.sqrt_eight_lambda_eta ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [gt_implies_trivial_gt, atom_collection]

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
