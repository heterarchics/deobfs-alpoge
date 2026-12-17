module
public import Proofs.field_step_inequality

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem bound_on_D_minus_o (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : linear_recurrence_and_polynomial_bounds p M} (hfin : hb.martingale_integrable)
    {D o o' offset_bound exists_gamma_beta_factorization S : ℝ} (h0 : D - o ≤ martingale_type_via_monotone_linear_growth.derivation_image ((0 : K) : OnePoint K) (t • F) hb + exists_gamma_beta_factorization)
    (hw : fin_sum_inclusion (hb.box_sum_over_finite_set w) F ≤ o') (eigenvalue_equation_for_P_e : hb.digit_weighted_with_piecewise_gamma + S ≤ D + o) (hS : offset_bound ≤ S) :
    offset_bound ≤ exists_gamma_beta_factorization + 2 * o + t * o' := by
  have h1 := field_step_inequality p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : fin_sum_inclusion (hb.box_sum_over_finite_set w) (t • F) = t * fin_sum_inclusion (hb.box_sum_over_finite_set w) F := inner_smul_right_normed_cone_structure _ _ _
  have h3 : (t : ℝ) * fin_sum_inclusion (hb.box_sum_over_finite_set w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
