module
public import Proofs.zmod_approximation_equidistribution
public import Proofs.schanuel_constants_filter
public import Proofs.good_regime_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
theorem _root_.bounded_height_framework.domination_data_structure.good_state_ae : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, good_state_structure s := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_t 100 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.aeval_bind1_substitution_eq 100 2 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.eventually_t_le_lam_le_J] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace good_state_structure
variable {s : Sc} (h : good_state_structure s)
include h
end good_state_structure
theorem _root_.bounded_height_framework.domination_data_structure.log_bound_eventually_good_regime_eventual_bounds_5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] [bounded_height_framework.domination_data_structure.shift_le_out (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ k ≤ m,
    400 * Real.log (s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [bounded_height_framework.domination_data_structure.triple_bound_on_w_and_v n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (bounded_height_framework.domination_data_structure.scaled_linear_product_le_T n C₀ hm),
    bounded_height_framework.domination_data_structure.eventually_c_le_t 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.lift_to_extended_index n C₀ := by
    have := Real.log_le_self (x := s.lift_to_extended_index n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.sc_log_nat_ceil_bound at this
    linarith
  have house_pow_le_pow_house : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.lift_to_extended_index n C₀ ^ (m + 1) :=
    calc ((s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.lift_to_extended_index n C₀ * s.lift_to_extended_index n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.lift_to_extended_index n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.sc_log_nat_ceil_bound n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.sc_log_nat_ceil_bound
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.bounded_height_framework.domination_data_structure.lower_bound_one_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, 1 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [bounded_height_framework.domination_data_structure.triple_bound_on_w_and_v n h,
    bounded_height_framework.domination_data_structure.eventually_c_le_t 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.sc_log_nat_ceil_bound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
