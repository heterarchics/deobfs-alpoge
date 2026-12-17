module

public import Proofs.embedding_height_approximation
public import Proofs.multi_point_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem existence_of_bounded_points {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : approximation_data_field_sieve_construction w (Box q)} {R D o z S S₁ radius_val : ℝ}
    (hr : matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : shift_invariance_bounds y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * radius_val) + 4 ≤ R')
    (X₀ : product_finite_type → Box q) (h_x_nonneg : uniform_random_variable X₀) :
    ∃ (shifted_argument : Fin k → w.A.M.F) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R'), (∀ v, w.A.finite_step_range_condition (shifted_argument v)) ∧
      (∀ v, w.d.D (shifted_argument v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (shifted_argument v) (t • (e.x_implies_M (ν v) y).Y X₀) ≤ t * (o + 3 * radius_val) + 4) ∧
      ∀ pt : ℤ × ℤ, good_point_condition_predicate_height_bounds ν pt →
        shift_invariance_bounds (to_multilinear_map hν pt t R' fun v => e.x_implies_M (ν v) y) (R' / t + o + 3 * radius_val + 5 / t)
          (w.d.D ((mk_configured_data hν shifted_argument R' hz).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * radius_val + 10 / t) := by
  obtain ⟨shifted_argument, hzI, hfin, h_diff_det, hdist, h_separation_2⟩ := multi_point_approximation hk hν ht (R₀ := R')
    (z := fun v => e.x_implies_M (ν v) y) (fun v => embedding_preserves_admissible_function_sieve e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ h_x_nonneg
  refine ⟨shifted_argument, hzI, hfin, h_diff_det, hdist, fun pt existence_special_eigenvector => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * radius_val + 5 / t = R' / t + (o + 3 * radius_val) + 5 / t := by ring
  rw [e1]
  exact h_separation_2 pt existence_special_eigenvector

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
