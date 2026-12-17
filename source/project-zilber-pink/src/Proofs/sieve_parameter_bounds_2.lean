module

public import Proofs.conditional_expectation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

structure automorphic_data_axioms (s : Sc) (n C₀ p : ℕ) : Prop where
  U36_one_plus_U_bound : 10 ≤ s.J
  t_lower_bound : 2 ≤ s.t
  discriminant_n_bound : (n : ℝ) + 1 ≤ s.t
  group_order_times_T_power_bound : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  tau_coefficient_quadratic_bound : 16 * s.lam ^ 2 * entropy_bound_function s ≤ 1
  h_log_weight_bound : ∀ k ≤ 2 * n + 51, Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) ≤ s.J
  h_log_bound_17 : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ) * s.J ^ 5 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)
  cone_monotonicity_cone_evaluation_decomposition : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1)
  p_ge_one : 1 ≤ p

theorem relation_kappa_a (c : ℕ) : ∀ᶠ s : Sc in good_filter, s.lam ^ c * entropy_bound_function s ≤ s.sc_inv_lam_pow_c c :=
  (eventually_entropy_bound c).and (eventually_c_le_J 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem eventual_polynomial_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in good_filter, ∀ p : product_dimension_structure C₀ s.J, automorphic_data_axioms s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [eventually_c_le_J 10, sc_growth_condition_eventually 4, eventually_c_le_t 4, eventually_c_le_t (n + 1), eventually_c_le_t (n * (C₀ + 1)),
    aeval_bind1_substitution_eq (1 + (2 * n + 51) * M) 1, relation_kappa_a 2, triple_bound_on_w_and_v n (by omega : 1 ≤ C₀)]
    with s left_kernel_of_one_minus_eps hA h4 ht ht' hl hk ⟨hD1, local_cont_diff_congruence, valuation_descend⟩ p
  obtain ⟨-, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := hA
  set B : ℝ := (s.lift_to_extended_index n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) valuation_descend
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ k, (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.weight_function_sieve_bilinear_intersection_axioms, B]
  have main_hypothesis_bundle_instance : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ main_hypothesis_bundle_instance (by norm_num)) main_result_with_hypotheses_padic_matrix_lie_algebra
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ main_hypothesis_bundle_instance (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.sc_inv_lam_pow_c at hk; nlinarith
  · have hD0 : 0 ≤ s.sc_log_nat_ceil_bound n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_compat_2
    rw [pow_one] at hl
    calc Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [log_height_upper_bound_height_bounds_and_monotonicity]; positivity)
            (by rw [log_height_upper_bound_height_bounds_and_monotonicity]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.sc_log_nat_ceil_bound n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have ring_equiv_mul_div_identity : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ring_equiv_mul_div_identity (Nat.cast_nonneg n)]
  · rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (log_height_upper_bound_height_bounds_and_monotonicity _).symm

namespace automorphic_data_axioms
variable {s : Sc} {n C₀ p : ℕ} (h : automorphic_data_axioms s n C₀ p)
include h
theorem J_at_least_two : 2 ≤ s.J := by linarith [h.U36_one_plus_U_bound]
theorem lam_pos_parameter_bounds_inequalities : 0 < s.lam := by linarith [h.t_lower_bound, h.group_order_times_T_power_bound]
theorem equals_lam : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos_parameter_bounds_inequalities.le
theorem inv_sq_bounds : 0 ≤ s.inv_sq ∧ s.inv_sq ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.t_lower_bound
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem ceiling_of_times_lam : s.lam ≤ epsilon_bound_v2 s.inv_sq s.lam ∧ (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.inv_sq_bounds
  have hl := h.lam_pos_parameter_bounds_inequalities
  rw [epsilon_bound_v2, hi_expand, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem le_good_regime_parameter_bounds : log_ratio_expr s.inv_sq ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.inv_sq_bounds
  have hq : 0 < 1 - s.inv_sq / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem rho_ge_one (r : ℕ) : 1 ≤ s.t_pow_r_eq r ∧ (s.t_pow_r_eq r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.t_lower_bound])
  have h2 : (s.t_pow_r_eq r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem rho_times_defect_at_most_one {ϱ : ℝ} (h_kernel_cond : ϱ ≤ 2 * s.lam) : 4 * ϱ * entropy_bound_function s ≤ 1 := by
  have hk := entropy_bound_nonneg s
  nlinarith [h.tau_coefficient_quadratic_bound, mul_nonneg (sub_nonneg.2 h_kernel_cond) hk,
    mul_nonneg (mul_nonneg h.lam_pos_parameter_bounds_inequalities.le hk) (by linarith [h.t_lower_bound, h.group_order_times_T_power_bound] : 0 ≤ 2 * s.lam - 1)]
theorem log_card_zmod_p_pow_n_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.h_log_bound_17.trans h.sq_le
theorem log_card_zmod_le_J {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.h_log_weight_bound k hk
theorem approx_le_div {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.J_at_least_two; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem weight_nnratio (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.U36_one_plus_U_bound])
  have i_two_ge_one : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.U36_one_plus_U_bound
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem power_monotone_in_exponent_sieve_parameter_estimates : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.p_ge_one) n.le_succ
theorem lower_bound_by_scaled_power (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.U36_one_plus_U_bound])
  nlinarith [h.cone_monotonicity_cone_evaluation_decomposition k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem ratio_upper_bound_by_inverse_fifth (k : ℕ) : (p : ℝ) ^ n / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.J_at_least_two; positivity
  refine h.approx_le_div (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.cone_monotonicity_cone_evaluation_decomposition k, mul_le_mul_of_nonneg_right h.power_monotone_in_exponent_sieve_parameter_estimates this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end automorphic_data_axioms

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
