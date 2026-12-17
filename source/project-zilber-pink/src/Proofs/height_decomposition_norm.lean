module

public import Proofs.energy_asymptotic
public import Proofs.height_recurrence_bounds
public import Proofs.valuation_preserving_map
public import Proofs.admissible_valuation_limit
import Proofs.projective_line_sum_identities
import Proofs.continuity_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) K]

theorem integral_data.evaluation_of_P_under_rank_bound (P : integral_data p M) :
    P.mf_from_embedding_finsupp.step_mean = P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean := by
  exact teichmuller_eval_continuity.evaluation_of_P_under_rank_bound P P.pointwise_bound_at_one_point
theorem integral_data.combined_evaluation_identity (P : integral_data p M) : ∑ j, (P.eval_fiber_at_infinity j).step_mean + ∑ a, ∑ b, (P.eval_linear_fiber_at_infinity a b).step_mean =
    (p + 1) * (P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean) := by
  exact teichmuller_eval_continuity.combined_evaluation_identity P
theorem integral_data.floor_log_theta_inverse_over_f (P : integral_data p M) : ∑ j, p_adic_norm_formula (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, p_adic_norm_formula (P.eval_linear_fiber_at_infinity a b) ^ 2 -
    p * (p_adic_norm_formula P.c.z ^ 2 + ∑ j, ∑ a, p_adic_norm_formula (P.z j a) ^ 2) ≤ p_adic_norm_formula P.mf_from_embedding_finsupp ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.indicator_energy_bound.and P.approximation_bound_with_error).exists
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    simpa using teichmuller_eval_continuity.sum_const_onepoint_zmod_teichmuller_eval_continuity_3 (p := p) (1 : ℝ)
  have key := hl.trans hu
  simp only [linear_function_of_x, product_sum_exchange, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, hc] at key
  linear_combination 2 * key + (2 * n + 3 - 2 * (p ^ 2 + p + 1) * P.c.R : ℝ) * P.evaluation_of_P_under_rank_bound +
    (2 * (p + 1) * P.c.R - 1 : ℝ) * P.combined_evaluation_identity
variable [CharP K p] [PerfectRing K p]
theorem lift_additivity_formula (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z
    let z_prime : M.F := ((chain_threshold_structure.main_conclusion_under_induction K p).Q f)⁻¹ • c.z'
    ∑ j, p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)) ^ 2 +
        ∑ a, ∑ b, p_adic_norm_formula (omega_comap p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b)) ^ 2 -
        p * (p_adic_norm_formula z₀ ^ 2 + ∑ j, ∑ a, p_adic_norm_formula (z j a) ^ 2) ≤
      p_adic_norm_formula (limit_of_frobenius_twists p (one_point_embedding_finset p K)
                          (lift_along_embedding p fun j => (omega_comap p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)).proj_map_x f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • z_prime) ^ 2 := by
  exact teichmuller_eval_continuity.approx_main_inequality integral_data.floor_log_theta_inverse_over_f integral_data.pointwise_bound_at_one_point f c z s
end entropy_decomposition_determinant.probabilistic_independence_bounds
