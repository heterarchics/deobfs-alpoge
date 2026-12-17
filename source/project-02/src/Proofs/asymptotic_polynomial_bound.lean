module
public import Proofs.projection_lipschitz_bounds
public import Proofs.schanuel_constants_filter
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.sieve_parameter_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
variable [bounded_height_framework.valuation_basis_data.growth_parameters]
open normed_smul_metric_space
theorem _root_.bounded_height_framework.valuation_basis_data.sieve_lambda_power_bound (c : ℕ)
    (h_shift_bound : 4 * c + 1 ≤ bounded_height_framework.valuation_basis_data.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, s.lam ^ c * sum_lo_sq_times s ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework.valuation_basis_data.eventually_entropy_bound c (bounded_height_framework.valuation_basis_data.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.valuation_basis_data.eventually_c_le_J 0 (bounded_height_framework.valuation_basis_data.bound_by_million (by norm_num))] with s h h0
  clear h_shift_bound
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.bounded_height_framework.valuation_basis_data.eventual_polynomial_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.valuation_basis_data.bounded_by_m (n : ℝ)] [bounded_height_framework.valuation_basis_data.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ p : divisibility_constraints_full C₀ s.J, solution_data_main_conjecture_and_valuation_frame s n C₀ p.1 := by
  filter_upwards [bounded_height_framework.valuation_basis_data.eventually_c_le_J 10 (bounded_height_framework.valuation_basis_data.bound_by_million (by norm_num)),
    bounded_height_framework.valuation_basis_data.eventually_t_le_lam_le_J,
    bounded_height_framework.valuation_basis_data.eventually_c_le_t (n + 1) (bounded_height_framework.valuation_basis_data.n_plus_one_le_T n),
    bounded_height_framework.valuation_basis_data.lam_dominates_poly_in_t 1 2 (bounded_height_framework.valuation_basis_data.bound_by_million (by norm_num)) (bounded_height_framework.valuation_basis_data.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.valuation_basis_data.sieve_lambda_power_bound 3 (bounded_height_framework.valuation_basis_data.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.valuation_basis_data.eventually_c_le_lam 16 (bounded_height_framework.valuation_basis_data.bound_by_million (by norm_num)),
    bounded_height_framework.valuation_basis_data.triple_bound_on_w_and_v n (by omega : 1 ≤ C₀),
    bounded_height_framework.valuation_basis_data.lam_dominates_poly_in_t ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (bounded_height_framework.valuation_basis_data.double_n_plus_52_times_affine_le_threshold_T n C₀) (bounded_height_framework.valuation_basis_data.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.valuation_basis_data.eventually_c_le_t ((n + 4) * C₀ + 21) (bounded_height_framework.valuation_basis_data.n_plus_four_C0_plus_21_le_threshold_T n C₀)]
    with s left_kernel_of_one_minus_eps ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ hn hsq hκ pow_k_eq_16 ⟨_, padic_lie_hyp, hbase⟩ nonvanishing_log_representation hc p
  set b : ℝ := (s.lift_to_extended_index n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h_pow_ineq : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h_pow_ineq.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ k, (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.weight_function_sieve_bilinear_intersection_axioms, hb]
  have h_dim_bound : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨left_kernel_of_one_minus_eps, ht, hn, main_result_with_hypotheses_padic_matrix_lie_algebra, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.sc_inv_lam_pow_c 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * sum_lo_sq_times s ≤ s.lam * s.lam ^ 2 * sum_lo_sq_times s := by gcongr; exact entropy_bound_nonneg s
      _ = s.lam ^ 3 * sum_lo_sq_times s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [log_height_upper_bound_height_bounds_and_monotonicity]; positivity) (by rw [log_height_upper_bound_height_bounds_and_monotonicity, pow_succ]; nlinarith [h_dim_bound k])
      _ = (k + 1) * s.restricted_involution_structure n C₀ := by rw [Real.log_pow, Sc.restricted_involution_structure]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.restricted_involution_structure n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity, pow_succ b]
    nlinarith [h_dim_bound k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_dim_bound k))]
  · rw [log_height_upper_bound_height_bounds_and_monotonicity, pow_succ b]
    nlinarith [h_dim_bound k]
namespace solution_data_main_conjecture_and_valuation_frame
variable {s : Sc} {n C₀ p : ℕ} (h : solution_data_main_conjecture_and_valuation_frame s n C₀ p)
include h
end solution_data_main_conjecture_and_valuation_frame
end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
