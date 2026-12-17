module
public import Proofs.weighted_function_bound
public import Proofs.sieve_equidistribution_estimate
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem scaled_vector_identity_cone_approximation_and_weight_bounds {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (local_embedding : Φ × Fin (r + 1) → grid_function_type)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (scaled_height h * total_step_count β r) * (total_step_count β r : ℝ≥0)⁻¹) •
        sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0) (weighted_function_existence.weighted_function_construction h η β r local_embedding) α =
      Real.toNNReal (scaled_height h) • weight_function_linear (ceiling_step_count β r) ((local_embedding α).iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η) := by
  have hρ : (total_step_count β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast (show total_step_count β r ≠ 0 by omega)
  have hc : Real.toNNReal (scaled_height h * total_step_count β r) * (total_step_count β r : ℝ≥0)⁻¹ = Real.toNNReal (scaled_height h) := by
    rw [mul_comm (scaled_height h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.mp l.isLt
  simp only [sieve_equidistribution.scaled_weight_family, weighted_function_existence.weighted_function_construction, weighted_function_existence.weight_coefficient, grid_function_type.iterative_join, is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((ceiling_step_count β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
