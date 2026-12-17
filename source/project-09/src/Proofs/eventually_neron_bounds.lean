module
public import Proofs.local_approximation
public import Proofs.schanuel_constants_filter
public import Proofs.good_regime_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shift_admissible_point
variable [bounded_height_framework.schanuel_constants.Schanuel_constants]
open normed_smul_metric_space
theorem _root_.bounded_height_framework.schanuel_constants.eventually_good_regime : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants.sc_filter, good_regime_structure s := by
  filter_upwards [bounded_height_framework.schanuel_constants.eventually_c_le_t 100 (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants.lam_dominates_poly_in_t 100 2 (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants.eventually_t_le_lam_le_J] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace good_regime_structure
variable {s : Sc} (h : good_regime_structure s)
include h
end good_regime_structure
theorem _root_.bounded_height_framework.schanuel_constants.log_bound_eventually_good_regime_eventual_bounds_4 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [bounded_height_framework.schanuel_constants.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants.bounded_by_m (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants.sc_filter, ∀ k ≤ m,
    400 * Real.log (s.pair_def n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [bounded_height_framework.schanuel_constants.eventually_triple_bound_on n h,
    bounded_height_framework.schanuel_constants.eventually_c_le_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (bounded_height_framework.schanuel_constants.scaled_linear_product_le_T n C₀ hm),
    bounded_height_framework.schanuel_constants.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.pair_def n C₀ := by
    have := Real.log_le_self (x := s.pair_def n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.sc_log_nat_ceil_bound at this
    linarith
  have house_pow_le_pow_house : (1 : ℝ) ≤ s.pair_def n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.pair_def n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.pair_def n C₀ ^ (m + 1) :=
    calc ((s.pair_def n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.pair_def n C₀ * s.pair_def n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.pair_def n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.pair_def n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.sc_log_nat_ceil_bound n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.sc_log_nat_ceil_bound
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.bounded_height_framework.schanuel_constants.lower_bound_one_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.schanuel_constants.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants.sc_filter, 1 ≤ s.pair_def n C₀ := by
  filter_upwards [bounded_height_framework.schanuel_constants.eventually_triple_bound_on n h,
    bounded_height_framework.schanuel_constants.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.sc_log_nat_ceil_bound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.shift_admissible_point
