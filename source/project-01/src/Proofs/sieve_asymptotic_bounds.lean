module
public import Proofs.probabilistic_independence_bounds_7
import Proofs.interval_endpoint_defs
import Proofs.orthogonal_pair_projection
public import Proofs.schanuel_constants_filter
public import Proofs.sieve_approximation_bounds_6

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework_2.schanuel_constants.growth_parameters]
open normed_smul_metric_space
theorem _root_.bounded_height_framework_2.schanuel_constants.eventually_lambda_bound : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants.good_filter, parameter_conditions s.inv_sq s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants.eventually_c_le_t 3 (bounded_height_framework_2.schanuel_constants.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants.bound_by_million (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine shift_join (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants.sqrt_bounds_eventually : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants.good_filter, s.t⁻¹ / 2 ≤ √(eval_option_pl_u s.inv_sq) ∧ √(eval_option_pl_u s.inv_sq) ≤ s.t⁻¹ := by
  filter_upwards [bounded_height_framework_2.schanuel_constants.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants.bound_by_million (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.inv_sq = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.le_eta⟩⟩
  have := h.h_eta_bound_7
  rw [e] at this ⊢
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants.scaled_lo_bounded_by_lam : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants.good_filter, 0 ≤ (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ∧
    (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ≤ s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants.bound_by_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.inv_sq s.lam := by linarith [h.lower_endpoint_bound]
  have h₄ : 0 ≤ eval_option_pl_u s.inv_sq := by linarith [h.h_eta_bound_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.le_eta, h.small]
    _ = s.lam := by ring
section galois_module_structure_galois_lattice_decomposition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {lam η α : ℝ} (T : bounded_computable_fn W n lam η)
end galois_module_structure_galois_lattice_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
