module

public import Proofs.multicomplex_approximation
public import Proofs.one_point_shifted_product
public import Proofs.sl2_approximation
public import Proofs.step_projection_volume

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.discriminant_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem approximation_degree_and_height_bound : ∃ C : ℝ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (shifted_argument : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R₀), (∀ v, w.A.finite_step_range_condition (shifted_argument v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((mk_configured_data hν shifted_argument R₀ hz).mk_step_function_data.support_pair ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (shifted_argument v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, norm_from_origin (shifted_argument v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.main_height_inequality_pullback_submodule_and_distance_bounds
  refine ⟨C, fun w k ν hν shifted_argument R₀ hz hfin hk hR H hH diff_helper h_nonneg_12 => ?_⟩
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A k := additive_combinatorics_sieve.build_sl2_family (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) shifted_argument R₀ hz hfin (Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v))) (Finset.mem_univ v))
  have hoff : E.twisted_all_steps_in_complement ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [diag_action_eq_linear_form E.tomatrix_step_function_data_structure (fun v => E.cast v)]
    simp [matrix_linear_form_apply, E, additive_combinatorics_sieve.build_sl2_family, matrix_from_fin3, h_nonneg_12 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact diff_helper v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : mk_configured_data hν shifted_argument R₀ hz = E.tomatrix_step_function_data_structure := rfl
  rw [hE, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end spectral_character_approximation.main_sieve_estimate.discriminant_bound_2
