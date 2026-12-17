module
public import Proofs.sieve_cone_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem smooth_number_mu_bound {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : parameter_conditions ω n k f β₀ h η) {β : Fin N × Fin k × Fin M} {j : ℕ} {μ : ℝ}
    (hb : weight_function_for_triple (n := k) f h η β j μ ≠ 0) : 2 * μ ≤ 3 * h := by
  obtain ⟨hh, hη, -, -, h_ball_bound_2, hβ₀, -, -⟩ := hw
  unfold weight_function_for_triple grid_function_type.iterative_join grid_function_type.exists_J_prime_halved at hb
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at hb
    by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - (β.2.1 : ℕ)
    · have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
      obtain ⟨-, hK⟩ := (h_ball_bound_2 β.1).2 _ hf
      have h1 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        linarith [Int.le_ceil (Real.log (μ / h) / η)]
      have h2 : Real.log (μ / h) ≤ 1 / 100 := by
        have h3 : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
          rwa [div_le_iff₀ hη] at h1
        linarith
      by_contra hc
      push_neg at hc
      have hq : 0 < μ / h := div_pos hμ hh
      have h4 := Real.one_sub_inv_le_log_of_pos hq
      have h5 : (μ / h)⁻¹ < 2 / 3 := by
        rw [inv_div, div_lt_iff₀ hμ]
        linarith
      linarith
    · rw [if_neg hj] at hb
      exact absurd rfl hb
  · rw [if_neg hμ] at hb
    exact absurd rfl hb

theorem smooth_number_scaled_membership {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : parameter_conditions ω n k f β₀ h η)
    (c₀ : ℝ≥0) (r : ℕ) (β : Fin N × Fin k × Fin M) (p : ℕ) :
    cone_evaluation_bounds.modulus_growth_condition_sieve_constructions p (c₀ • combined_weight_element_with_hbar (n := k) f h η r h β) := by
  intro i j μ _
  simp only [Pi.smul_apply, combined_weight_element_with_hbar, weight_function_adjusted, smul_eq_mul]
  by_cases hb : weight_function_for_triple (n := k) f h η β j μ = 0
  · simp [hb]
  · gcongr
    all_goals first
      | (have hμ := smooth_number_mu_bound hw hb
         have hh : 0 < h := hw.1
         rw [sub_nonneg, div_le_one (by positivity)]
         exact hμ)
      | (have hs : (((i.succ : Fin (r + 1)) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by simp
         simp only [cone_evaluation_bounds.density_x, Fin.coe_castSucc]
         linarith)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
