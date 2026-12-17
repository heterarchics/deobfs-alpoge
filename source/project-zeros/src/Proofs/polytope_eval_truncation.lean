module

public import Proofs.weight_sieve_construction
public import Proofs.grid_weighted_sums

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift

theorem min_truncation_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (cap_at_threshold P θ).iterative_join h η = fun j μ => min (P.iterative_join h η j μ) θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, cap_at_threshold]
  split_ifs <;> simp

theorem subtraction_shift_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (subtract_threshold_sieve_construction_estimates P θ).iterative_join h η = fun j μ => P.iterative_join h η j μ - θ := by
  funext j μ
  simp only [grid_function_type.iterative_join, subtract_threshold_sieve_construction_estimates]
  split_ifs <;> simp

theorem scalar_mult_eval (c : ℝ≥0) (P : grid_function_type) (h η : ℝ) : (scalar_multiply_weight c P).iterative_join h η = c • P.iterative_join h η := by
  funext j μ
  simp only [grid_function_type.iterative_join, scalar_multiply_weight, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem midpoint_linear (P P' : grid_function_type) (h η : ℝ) :
    (scalar_multiply_weight (1 / 2) (P + P')).iterative_join h η = (1 / 2 : ℝ≥0) • (P.iterative_join h η + P'.iterative_join h η) := by
  funext j μ
  simp only [grid_function_type.iterative_join, scalar_multiply_weight, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem trunc_half_plus_theta_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (scalar_multiply_weight (1 / 2) (P + cap_at_threshold P θ)).iterative_join h η =
      (1 / 2 : ℝ≥0) • (P.iterative_join h η + fun j μ => min (P.iterative_join h η j μ) θ) := by
  rw [midpoint_linear, min_truncation_eval]

theorem trunc_half_minus_theta_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (scalar_multiply_weight (1 / 2) (P + subtract_threshold_sieve_construction_estimates P θ)).iterative_join h η =
      (1 / 2 : ℝ≥0) • (P.iterative_join h η + fun j μ => P.iterative_join h η j μ - θ) := by
  rw [midpoint_linear, subtraction_shift_eval]

variable {P P' : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ}

theorem trunc_preserves_property_polytope_eval_truncation_shift (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (θ : ℝ≥0) : (cap_at_threshold P θ).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [cap_at_threshold]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [cap_at_threshold, h3 j k hj]
  · refine h4 j k fun h0 => kernel_nonzero_2 ?_
    simp [cap_at_threshold, h0]

theorem shift_preserves_property_polytope_eval_truncation_shift (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (θ : ℝ≥0) : (subtract_threshold_sieve_construction_estimates P θ).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [subtract_threshold_sieve_construction_estimates]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [subtract_threshold_sieve_construction_estimates, h3 j k hj]
  · refine h4 j k fun h0 => kernel_nonzero_2 ?_
    simp [subtract_threshold_sieve_construction_estimates, h0]

theorem scaling_preserves_property_polytope_eval_truncation_shift (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (scalar_multiply_weight c P).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [scalar_multiply_weight]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [scalar_multiply_weight]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [scalar_multiply_weight, h3 j k hj]
  · refine h4 j k fun h0 => kernel_nonzero_2 ?_
    simp [scalar_multiply_weight, h0]

theorem midpoint_preserves_property_polytope_eval_truncation_shift (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hP' : P'.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) : (scalar_multiply_weight (1 / 2) (P + P')).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_coeff_eq_5, h2', h_g3_fixed, h_a4_ne_zero⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [scalar_multiply_weight, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (h_coeff_eq_5 k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [scalar_multiply_weight, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [scalar_multiply_weight, h3 j k hj, h_g3_fixed j k hj]
  · by_cases h0 : P j k = 0
    · refine h_a4_ne_zero j k fun k_nonneg => kernel_nonzero_2 ?_
      simp [scalar_multiply_weight, h0, k_nonneg]
    · exact h4 j k h0

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.polytope_eval_truncation_shift
