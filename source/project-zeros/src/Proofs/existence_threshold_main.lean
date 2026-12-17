module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.predicate_log_transfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem existence_of_threshold_bijective_pairing_existence (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    valuation_ordering_property (scaled_box_rescaling q₁ Y.y) cost_structure (10 * h_cost + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have house_pow_le_pow_house : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc) H.step.pow_le
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) house_pow_le_pow_house
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) house_pow_le_pow_house
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have zero_character_bounded_denominator : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_q1_ne_zero : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_log_nonneg_59 : 0 ≤ Real.log q := Real.log_nonneg zero_character_bounded_denominator
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_q1_ne_zero.le (one_le_pow₀ analytic_approx)) H.q1_t_pow_le_q
  have last_component_12 : Real.log q₁ ≤ Real.log q := Real.log_le_log h_q1_ne_zero h_q1_le_q_3
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ cost_structure := by
    rw [H.cost_structure_2]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.log_q_le_t h_log_nonneg_59 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have h_sum_log_bound_2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ cost_structure :=
    le_trans (mul_le_mul_of_nonneg_left last_component_12 (Nat.cast_nonneg _)) hsum
  have third_component_5 := predicate_transfer_with_log_bound (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_sum_log_bound_2)
  have aeval_homogeneous_scaling_span_integrality_transcendence := smul_preserves_property_predicate_height_bounds 10 third_component_5
  refine monotone_predicate_height_bounds_3 aeval_homogeneous_scaling_span_integrality_transcendence ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
