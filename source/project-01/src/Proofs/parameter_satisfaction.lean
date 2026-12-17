import Proofs.diophantine_approximation_estimates

noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem parameter_satisfaction_main_result_estimates_3 : parameter_satisfaction_main_result_estimates_2 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s := (bounded_height_framework_2.schanuel_constants_2.bound_by_million le_rfl).trans ok.1
  have main_result_with_hypotheses_padic_matrix_lie_algebra : bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s ≤ s.lam := by
    simpa using ok.t_pow_a_le_lam (a := 1) (by have := w.exponent; omega)
  have h_compat_2 : s.lam ≤ s.J := by simpa using ok.lam_pow_a_le_J (a := 1) (by have := K.h_be_lower_bound; omega)
  have left_kernel_of_one_minus_eps : 2 ≤ s.J := by linarith
  have h_j_ge_nine : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  refine ⟨⟨?_, by rw [bounded_height_framework_2.schanuel_constants_2.inv_sq]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)).trans ok.1, ok.t_pow_a_le_lam w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [bounded_height_framework_2.schanuel_constants_2.inv_sq, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end bounded_height_framework_2.E.main_result_estimates
