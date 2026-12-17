module

public import Proofs.projection_lipschitz_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

structure solution_data_main_conjecture_and_valuation_frame (s : Sc) (n C₀ p : ℕ) : Prop where
  U36_one_plus_U_bound : 10 ≤ s.J
  t_lower_bound : 2 ≤ s.t
  n_le_g : (n : ℝ) + 1 ≤ s.t
  group_order_times_T_power_bound : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  tau_coefficient_quadratic_bound : 16 * s.lam ^ 2 * sum_lo_sq_times s ≤ 1
  h_log_weight_bound : ∀ k ≤ 2 * n + 51, Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) ≤ s.J
  h_log_bound_17 : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ) * s.J ^ 5 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)
  scaled_integral_closure_le_join : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)
  p_ge_one : 1 ≤ p

theorem sieve_lambda_power_bound (c : ℕ) : ∀ᶠ s : Sc in good_filter, s.lam ^ c * sum_lo_sq_times s ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_entropy_bound c, eventually_c_le_J 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl

theorem eventual_polynomial_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ p : divisibility_constraints_full C₀ s.J, solution_data_main_conjecture_and_valuation_frame s n C₀ p.1 := by
  filter_upwards [eventually_c_le_J 10, eventually_t_le_lam_le_J, eventually_c_le_t (n + 1), lam_dominates_poly_in_t 1 2, sieve_lambda_power_bound 3, eventually_c_le_lam 16, triple_bound_on_w_and_v n (by omega : 1 ≤ C₀),
    lam_dominates_poly_in_t ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, eventually_c_le_t ((n + 4) * C₀ + 21)]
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
theorem J_at_least_two : 2 ≤ s.J := by linarith [h.U36_one_plus_U_bound]
theorem lam_pos_parameter_bounds_inequalities : 0 < s.lam := by linarith [h.t_lower_bound, h.group_order_times_T_power_bound]
theorem equals_lam : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos_parameter_bounds_inequalities.le
theorem inv_sq_bounds : 0 ≤ s.inv_sq ∧ s.inv_sq ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.t_lower_bound
  exact ⟨by unfold Sc.inv_sq; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem ceiling_of_times_lam : s.lam ≤ epsilon_bound_v2 s.inv_sq s.lam ∧ (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.inv_sq_bounds
  have := h.lam_pos_parameter_bounds_inequalities
  rw [epsilon_bound_v2, Real.coe_toNNReal _ (by unfold hi_embedding; positivity), hi_embedding]
  constructor <;> nlinarith
theorem le_eta : kernel_weight s.inv_sq ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.inv_sq_bounds
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem rho_ge_one (r : ℕ) : 1 ≤ s.valuation_subring_ring_hom_quadratic_adjoin_valuation r ∧ (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.t_lower_bound])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem rho_times_defect_at_most_one {ϱ : ℝ} (h_kernel_cond : ϱ ≤ 2 * s.lam) : 4 * ϱ * sum_lo_sq_times s ≤ 1 := by
  have := entropy_bound_nonneg s
  have h1 : 1 ≤ s.lam := by linarith [h.t_lower_bound, h.group_order_times_T_power_bound]
  have : ϱ * sum_lo_sq_times s ≤ 2 * s.lam ^ 2 * sum_lo_sq_times s := by gcongr; nlinarith
  nlinarith [h.tau_coefficient_quadratic_bound, mul_nonneg (sq_nonneg s.lam) (entropy_bound_nonneg s)]
theorem log_card_zmod_p_pow_n_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.h_log_bound_17.trans h.sq_le
theorem log_card_zmod_variant_le_J {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.h_log_weight_bound k hk
theorem almost_leq_div {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.U36_one_plus_U_bound]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem weight_nnratio (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith [h.U36_one_plus_U_bound]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one left_kernel_of_one_minus_eps]; exact h.U36_one_plus_U_bound)
theorem power_monotone_in_exponent_sieve_parameter_estimates : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.p_ge_one) (by omega)
theorem two_p_pow_n1_le (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.U36_one_plus_U_bound]))).trans (h.scaled_integral_closure_le_join k)
theorem ratio_upper_bound_by_inverse_fifth (k : ℕ) : (p : ℝ) ^ n / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.almost_leq_div (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.scaled_integral_closure_le_join k))
  have := h.power_monotone_in_exponent_sieve_parameter_estimates
  have : 0 < s.J := by linarith [h.U36_one_plus_U_bound]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end solution_data_main_conjecture_and_valuation_frame

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
