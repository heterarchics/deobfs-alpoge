module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem log_polynomial_bound_log_polynomial_estimate {T k q : ℝ} (hT : 100 ≤ T) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ T ^ 61) (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ T) :
    Real.log (1 + (k + 2 + q)) ≤ T ^ 2 := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have one_le_pow_t : T ≤ T ^ 61 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have h1 : 1 + (k + 2 + q) ≤ T ^ 62 := by
    have he : T ^ 62 = T * T ^ 61 := by ring
    rw [he]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - 1 by linarith) (show (0 : ℝ) ≤ T ^ 61 - T by linarith)]
  have hpos : 0 < 1 + (k + 2 + q) := by linarith
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (1 + (k + 2 + q)) ≤ Real.log (T ^ 62) := Real.log_le_log hpos h1
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by linarith
    _ ≤ T ^ 2 := by nlinarith

end additive_combinatorics_sieve.implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms
