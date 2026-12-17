module
public import Proofs.rational_approx_sum
public import Proofs.field_galois_approximation_lipschitz
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem gray_code_list {y_coord Y_function_t_eq_s_plus_one iterate_bound_by_next_a pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E span_of_rational_lattice derivation_approximation_framework : ℝ} (ν : w.geometric_data)
    (hA : w.IsRat y_coord R B) (hB : w.IsRat Y_function_t_eq_s_plus_one R B) (h_val_bound_9 : w.corrected_integral_def ν y_coord ≤ span_of_rational_lattice) (h_dep_2 : w.corrected_integral_def ν Y_function_t_eq_s_plus_one ≤ derivation_approximation_framework)
    (h_val_nonneg : dist y_coord iterate_bound_by_next_a ≤ E) (d_le_b : dist Y_function_t_eq_s_plus_one pB ≤ E) (step_mean_zero_6 : Φ₁.step_mean = 0) (h_phi2_mean_zero : Φ₂.step_mean = 0)
    (hΦ₁ : w.approximation_sequence Φ₁ R B₁ δ) (hΦ₂ : w.approximation_sequence Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ)) ∧
      dist y ((iterate_bound_by_next_a ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.corrected_integral_def ν y ≤ span_of_rational_lattice + derivation_approximation_framework + 2 * B₁ - combine_integrals ν Φ₁ - combine_integrals ν Φ₂ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ) +
        30 * δ * w.weighted_log_distance ν := by
  obtain ⟨v₁, hv₁, h_good_hypotheses_3, h_approx_pair_3⟩ :=
    rational_approximation_pair w (S := R + R + 4) (E := δ + 8 * δ) hB step_mean_zero_6 hΦ₁ hδ hδ1 hR hR rfl rfl
  have approximation_sequence_2 : w.approximation_sequence v₁ (2 * (R + R + 4)) (w.conductor_sum v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, h_good_hypotheses_2, h_approx_pair⟩ :=
    rational_approximation_pair w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean approximation_sequence_2 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, h_d_eq_eval⟩ :=
    rational_approximation_pair w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ h_phi2_mean_zero hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.supported_by_K_only := lt_of_lt_of_le (by exact_mod_cast w.card_D_pos) w.card_D_le_bound
  set Λ := Real.log (100 * R / δ) with hΛ
  have h_norm_nonzero : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have nonvanishing_log_representation : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.supported_by_K_only * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.supported_by_K_only * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (nonvanishing_log_representation _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.supported_by_K_only * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.supported_by_K_only * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (nonvanishing_log_representation _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.supported_by_K_only * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.supported_by_K_only * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (nonvanishing_log_representation _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.supported_by_K_only * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le h_norm_nonzero) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra v₂ Φ₂ (iterate_bound_by_next_a ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (y_coord ⊞₂ v₁) (iterate_bound_by_next_a ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra y_coord v₁ iterate_bound_by_next_a (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (Y_function_t_eq_s_plus_one ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra Y_function_t_eq_s_plus_one Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((iterate_bound_by_next_a ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.weighted_log_distance ν := mul_nonneg hδ.le (additive_combinatorics_sieve.Field.field_galois_approximation.lipschitz_constant_nonneg ν)
    have hd₁ : w.corrected_integral_def ν v₁ = w.conductor_sum v₁ - combine_integrals ν v₁ := rfl
    have k₁ := h_approx_pair_3 ν
    have k₂ := h_approx_pair ν
    have k₃ := h_d_eq_eval ν
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
