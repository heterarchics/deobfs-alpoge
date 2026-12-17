module
public import Proofs.admissible_valuation_limit

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem field_step_inequality (s w : OnePoint K) (z : M.F) {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.derivation_image s z ξ - ξ.digit_weighted_with_piecewise_gamma ≤ fin_sum_inclusion (ξ.box_sum_over_finite_set w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := triangle_inequality_circumradius_bound p hb.symm z 0 hξ
  rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, normed_smul_metric_space.op_zero_right] at h
  have h2 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation ξ (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ z) w
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity] at h2
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
