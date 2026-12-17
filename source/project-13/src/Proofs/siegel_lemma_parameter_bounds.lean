import Proofs.projection_lipschitz_bounds
import Proofs.schanuel_constants
import Proofs.power_ordering_triple_approx
import Proofs.sieve_parameter_bounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
structure _root_.bounded_height_framework.schanuel_constants_2.large_params_struct (s : Sc) (n C₀ p : ℕ) : Prop where
  U36_one_plus_U_bound : 10 ≤ s.J
  t_lower_bound : 2 ≤ (bounded_height_framework.schanuel_constants_2.scale_param s)
  pair_n_le_m_plus_one : (n : ℝ) + 1 ≤ (bounded_height_framework.schanuel_constants_2.scale_param s)
  group_order_times_T_power_bound : (bounded_height_framework.schanuel_constants_2.scale_param s) ≤ s.lam
  sq_le : (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 ≤ s.J
  weight_bound_n_plus_one_times_k_sq : 16 * s.lam ^ 2 * sum_lo_sq_times s ≤ 1
  h_log_weight_bound : ∀ k ≤ 2 * n + 51, Real.log (s.S_bound n C₀ k) ≤ s.J
  h_log_bound_8 : Real.log (p ^ n : ℕ) ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2
  ratio : ∀ k, 2 * (s.S_bound n C₀ k : ℝ) * s.J ^ 5 ≤ s.S_bound n C₀ (k + 1)
  scaled_integral_closure_le_join : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.S_bound n C₀ (k + 1)
  p_ge_one : 1 ≤ p
theorem _root_.bounded_height_framework.schanuel_constants_2.sieve_lambda_power_bound (c : ℕ)
    (h_shift_bound : 4 * c + 1 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, s.lam ^ c * sum_lo_sq_times s ≤
        s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_lambda_power_entropy_bound c (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.J_dominates_constant 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s h h0
  clear h_shift_bound
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.bounded_height_framework.schanuel_constants_2.sieve_parameters_exist_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ p :
        divisibility_constraints_full C₀ s.J, bounded_height_framework.schanuel_constants_2.large_params_struct s n C₀ p.1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.J_dominates_constant 10 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.ordering_chain_eventually,
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually (n + 1) (bounded_height_framework.schanuel_constants_2.n_plus_one_le_T n),
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.sieve_lambda_power_bound 3 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 16 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.combined_triple_inequality n (by omega : 1 ≤ C₀),
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (bounded_height_framework.schanuel_constants_2.double_n_plus_52_times_affine_le_threshold_T n C₀)
        (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually ((n + 4) * C₀ + 21) (bounded_height_framework.schanuel_constants_2.threshold_bound_schanuel_constants_3 n C₀)]
    with s left_kernel_of_one_minus_eps ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat⟩ hn hsq hκ pow_k_eq_16 ⟨_, padic_lie_hyp, hbase⟩ nonvanishing_log_representation hc p
  set b : ℝ := (s.pair_def n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h_pow_ineq_2 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h_pow_ineq_2.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ k, (s.S_bound n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.S_bound, hb]
  have h_dim_bound : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨left_kernel_of_one_minus_eps, ht, hn, main_result_with_hypotheses_padic_matrix_lie_algebra, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.sc_inv_lam_pow_c 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * sum_lo_sq_times s ≤ s.lam * s.lam ^ 2 * sum_lo_sq_times s := by gcongr; exact entropy_bound_nonneg s
      _ = s.lam ^ 3 * sum_lo_sq_times s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.S_bound n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [log_height_upper_bound_height_bounds_and_monotonicity]; positivity) (by rw [log_height_upper_bound_height_bounds_and_monotonicity, pow_succ]; nlinarith [h_dim_bound k])
      _ = (k + 1) * s.sc_log_nat_ceil_bound n C₀ := by rw [Real.log_pow, Sc.sc_log_nat_ceil_bound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (bounded_height_framework.schanuel_constants_2.scale_param s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.sc_log_nat_ceil_bound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 := by nlinarith
  · rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity, pow_succ b]
    nlinarith [h_dim_bound k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_dim_bound k))]
  · rw [log_height_upper_bound_height_bounds_and_monotonicity, pow_succ b]
    nlinarith [h_dim_bound k]
namespace large_params_struct
variable {s : Sc} {n C₀ p : ℕ} (h : bounded_height_framework.schanuel_constants_2.large_params_struct s n C₀ p)
include h
theorem _root_.bounded_height_framework.schanuel_constants_2.large_params_struct.J_at_least_two : 2 ≤ s.J := by linarith [h.U36_one_plus_U_bound]
theorem _root_.bounded_height_framework.schanuel_constants_2.large_params_struct.log_card_zmod_bound_sieve_parameter_estimates [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤
    s.J := by
  rw [ZMod.card]
  exact h.h_log_bound_8.trans h.sq_le
theorem _root_.bounded_height_framework.schanuel_constants_2.large_params_struct.weight_nnratio (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤
    s.J⁻¹ ^ a := by
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith [h.U36_one_plus_U_bound]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity)
      (by rw [← div_eq_mul_inv, div_le_one left_kernel_of_one_minus_eps]; exact h.U36_one_plus_U_bound)
end large_params_struct
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
