import Proofs.probabilistic_independence_bounds_6
import Proofs.interval_endpoint_defs
import Proofs.orthogonal_pair_projection
import Proofs.schanuel_constants
import Proofs.probabilistic_approximation
import Proofs.sieve_approximation_bounds_5

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_satisfies_condition : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter,
    parameter_conditions (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s ht hl
  have h : (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ := by positivity
  refine shift_join (by change 0 < (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ ^ 2; positivity) ?_ hl
  change (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.bounded_height_framework.schanuel_constants_2.scaled_lo_bounded_by_lam : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, 0 ≤
    (1 + 3 / √(bounded_height_framework.schanuel_constants_2.scale_param s)) * lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ∧
    (1 + 3 / √(bounded_height_framework.schanuel_constants_2.scale_param s)) * lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤
        s.lam := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_satisfies_condition,
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(bounded_height_framework.schanuel_constants_2.scale_param s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(bounded_height_framework.schanuel_constants_2.scale_param s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by linarith [h.lower_endpoint_bound]
  have h₄ : 0 ≤ eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) := by linarith [h.h_eta_bound_4, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(bounded_height_framework.schanuel_constants_2.scale_param s)) * lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤
        (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.le_eta, h.small]
    _ = s.lam := by ring
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
