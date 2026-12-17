import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data

theorem prop_i_chain_implication_holds : prop_i_sieve_bilinear_intersection_axioms := by
  intro h_intro_133 h_weight_bound_8 bilinear_axioms h_intro_context h_dep_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have h_sieve_inequality := hK.twelve_times_sum_over_eta_le_mu
  have h_sqrt_nonneg_2 : 0 ≤ K.S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
  have transpose_bound := hK.measurable_matrix_transpose_bound_by_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_q_pow_i_le_q_pow_j (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.q_pow_ge_one 59
    push_cast at h₁
    linarith
  have sieve_card_bound : (c : ℝ) * K.μ + c' * K.μ + K.S.sieve_constant < K.S.card := by
    refine hK.x_lt_card ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.sieve_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_sum_bound_24 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num))
  have ideal_restriction_norm_bound := (h_dep_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_sum_bound_24)
  have low_bound_apply := (h_dep_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_sum_bound_24)
  have hπ := hK.normalized_squared_norm.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.circuit_decomposition_def Z w d x f j m →
      K.S.multiplicative_homomorphism_structure Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_intro_133 K.S).mono hx.2 le_rfl fun P hP hR => (bilinear_axioms K.S P Z w d x f _ hP hR).of_target x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_intro_context K.S Z w a b y y' e e' _ _ _ hF ideal_restriction_norm_bound low_bound_apply (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') sieve_card_bound
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_weight_bound_8 K.S a b).2.2⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
