module
public import Proofs.cone_eval_mod_p
public import Proofs.cone_measure_telescoping
public import Proofs.witt_vector_frobenius
public import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_membership_coefficients
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

theorem cone_membership_from_open_set {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : spectral_character_approximation.cone_evaluation_bounds.antitone_finitely_supported n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ open_interval_one_to_p p) (l : Fin (r + 1)) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (spectral_character_approximation.cone_evaluation_bounds.scalar_multiple_of_set_sequence c U l) := by
  have hg : ∀ μ, combined_subspace U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold combined_subspace
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (combined_subspace U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [spectral_character_approximation.cone_evaluation_bounds.scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [spectral_character_approximation.cone_evaluation_bounds.scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [spectral_character_approximation.cone_evaluation_bounds.scalar_multiple_of_set_sequence, hc.2 l j hj]

theorem cone_zero_coefficient (n : ℕ) : additive_combinatorics_sieve.Cone.top_val p n (fun _ _ => 0) = 0 := by
  simp [additive_combinatorics_sieve.Cone.top_val, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, integral_single]

end spectral_character_approximation.cone_evaluation_bounds.cone_membership_coefficients
