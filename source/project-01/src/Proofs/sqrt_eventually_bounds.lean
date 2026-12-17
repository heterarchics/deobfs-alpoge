module
public import Proofs.probabilistic_independence_bounds_7
import Proofs.interval_endpoint_defs
import Proofs.orthogonal_pair_projection
public import Proofs.schanuel_growth_parameters
public import Proofs.local_approximation_property
public import Proofs.sieve_approximation_bounds_6

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, parameter_conditions (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s ht hl
  have h : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := by positivity
  refine shift_join (by change 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2; positivity) ?_ hl
  change (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.sqrt_bounds_eventually : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ / 2 ≤ √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) ∧ √(eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s h ht
  have h0 : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ := by positivity
  have e : (bounded_height_framework_2.schanuel_constants_2.inv_sq s) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.le_eta⟩⟩
  have := h.h_eta_bound_7
  rw [e] at this ⊢
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.scaled_lo_bounded_by_lam : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, 0 ≤ (1 + 3 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ∧
    (1 + 3 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_lambda_bound,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam := by linarith [h.lower_endpoint_bound]
  have h₄ : 0 ≤ eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) := by linarith [h.h_eta_bound_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) * lo (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.le_eta, h.small]
    _ = s.lam := by ring
section galois_module_structure_galois_lattice_decomposition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {lam η α : ℝ} (T : bounded_computable_fn W n lam η)
end galois_module_structure_galois_lattice_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
