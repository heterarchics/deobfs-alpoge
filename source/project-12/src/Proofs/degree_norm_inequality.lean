module

public import Proofs.energy_inequality_bound
public import Proofs.height_bound_recurrence
public import Proofs.val_preserving_map_projection
public import Proofs.admissible_valuation_limit
import Proofs.onepoint_zmod_evaluation
import Proofs.teichmuller_eval_continuity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem integral_data.eval_decompose_teichmuller_eval_continuity_4 (P : integral_data p M) : P.V_sum.step_mean = P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean :=
  teichmuller_eval_continuity.eval_decompose_teichmuller_eval_continuity_4 P P.height_bound_one_point
theorem integral_data.combined_eval_identity (P : integral_data p M) : ∑ j, (P.eval_fiber_at_infinity j).step_mean + ∑ a, ∑ b, (P.eval_linear_fiber_at_infinity a b).step_mean =
    (p + 1) * (P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean) := teichmuller_eval_continuity.combined_eval_identity P
theorem integral_data.fiber_card (P : integral_data p M) : ∑ j, norm_from_origin (P.eval_fiber_at_infinity j) ^ 2 + ∑ a, ∑ b, norm_from_origin (P.eval_linear_fiber_at_infinity a b) ^ 2 -
    p * (norm_from_origin P.c.z ^ 2 + ∑ j, ∑ a, norm_from_origin (P.z j a) ^ 2) ≤ norm_from_origin P.V_sum ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.quadratic_integral_bound.and P.zmod_truncate).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.eval_decompose_teichmuller_eval_continuity_4
  have hP := P.combined_eval_identity
  simp only [linear_function_of_x, quadratic_expression_probabilistic_independence_bounds, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.eval_linear_fiber_at_infinity a b).step_mean =
      (p + 1) * (P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean) - ∑ j, (P.eval_fiber_at_infinity j).step_mean := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem half_module (f : ℕ) (c : pair_with_step_bound M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z
    let z_prime : M.F := ((chain_threshold_structure.iterated_frobenius K p).Q f)⁻¹ • c.z'
    ∑ j, norm_from_origin (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)) ^ 2 + ∑ a, ∑ b, norm_from_origin (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_linear_fiber_function z a b)) ^ 2 -
        p * (norm_from_origin z₀ ^ 2 + ∑ j, ∑ a, norm_from_origin (z j a) ^ 2) ≤
      norm_from_origin (limit_of_frobenius_twists p (one_point_embedding_finset p K) (lift_along_embedding p fun j => (limit_under_at_top_construction p (one_point_embedding_finset p K) (lift_fiber_function z₀ z j)).proj_map_x f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • z_prime) ^ 2 := teichmuller_eval_continuity.lhs_le_rhs_main integral_data.fiber_card integral_data.height_bound_one_point f c z s
end entropy_decomposition_determinant.probabilistic_independence_bounds
