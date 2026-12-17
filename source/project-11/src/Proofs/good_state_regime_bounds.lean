import Proofs.local_approximation
import Proofs.schanuel_growth_parameters
import Proofs.prime_lift_sparsity_bound
import Proofs.good_regime_bounds
import Mathlib.Algebra.Order.Star.Real

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
structure _root_.bounded_height_framework.schanuel_constants_2.good_state_structure (s : Sc) : Prop where
  t : 100 ≤ (bounded_height_framework.schanuel_constants_2.scale_param s)
  lam : 100 * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_ae : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, bounded_height_framework.schanuel_constants_2.good_state_structure s := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 100 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 100 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_two_le_t_le_lam_le_J] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace good_state_structure
variable {s : Sc} (h : bounded_height_framework.schanuel_constants_2.good_state_structure s)
include h
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.good_state_pos : 0 < (bounded_height_framework.schanuel_constants_2.scale_param s) := by linarith [h.t]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.good_state_sq_bound : 100 * (bounded_height_framework.schanuel_constants_2.scale_param s) ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 := by nlinarith [h.t]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_ge_100 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.good_state_sq_bound]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_ge_1 : 1 ≤ s.lam := by linarith [h.lam_ge_100]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.sieve_lambda_positive : 0 < s.lam := by linarith [h.lam_ge_100]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.scaled_lambda_positive (a : ℕ) : 0 < (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a := pow_pos (inv_pos.2 h.good_state_pos) a
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 (c : ℕ) : 0 < s.sc_inv_lam_pow_c c := pow_pos (inv_pos.2 h.sieve_lambda_positive) c
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.scaled_lambda_antitone {a b : ℕ} (hab : a ≤ b) : (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) b ≤ (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.good_state_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a ≤ b) : s.sc_inv_lam_pow_c b ≤ s.sc_inv_lam_pow_c a :=
  pow_le_pow_of_le_one (inv_pos.2 h.sieve_lambda_positive).le (inv_le_one_of_one_le₀ h.lam_ge_1) hab
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.g_le_one (c : ℕ) : s.sc_inv_lam_pow_c c ≤ 1 := h.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (Nat.zero_le c)
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_times_g_one_eq_one : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ h.sieve_lambda_positive.ne']
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.t_pow_times_shift (r a : ℕ) : (bounded_height_framework.schanuel_constants_2.scale_param s) ^ r * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) (a + r) = (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a := by
  rw [bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a, bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.good_state_pos.ne', one_pow, mul_one]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.succ_bound (a : ℕ) : 100 * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) (a + 1) ≤ (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a := by
  rw [← h.t_pow_times_shift 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.scaled_lambda_positive _).le
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.f_strict_decay {a b : ℕ} (hab : a < b) : 100 * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) b ≤ (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.scaled_lambda_antitone hab) (by norm_num)) (h.succ_bound a)
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.pos_bounded {a : ℕ} (ha : 0 < a) : 100 * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) a ≤ 1 := h.f_strict_decay ha
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.two_pow_q_le_C {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.lam_ge_1 hab
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_pow_strict_growth_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.lam_ge_100 (pow_pos h.sieve_lambda_positive a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.two_pow_q_le_C hab
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_pow_ge_one (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.lam_ge_1
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.nat_sum_power_bound {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lam_pow_strict_growth_good_regime_parameter_bounds_3 ha, h.lam_pow_strict_growth_good_regime_parameter_bounds_3 hb, h.lam_pow_ge_one m]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.lam_t_sq_bound : 100 * (s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.sieve_lambda_positive]
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.J_le_J_cubed_good_regime_parameter_bounds_3 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.lam_ge_1.trans h.J) three_ne_zero
end good_state_structure
theorem _root_.bounded_height_framework.schanuel_constants_2.opaque_base_ge_one_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, 1 ≤ s.sieve_main_bound n C₀ := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.triple_bound_on_w_and_v n h,
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.sc_log_nat_ceil_bound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
