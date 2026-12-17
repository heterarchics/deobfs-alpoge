module
public import Proofs.approximation_transfer_bounds_2
public import Proofs.schanuel_constants_filter
public import Proofs.sieve_asymptotic_bounds
public import Proofs.sieve_approximation_growth_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
theorem _root_.bounded_height_framework.domination_data_structure.J_bound_by_floor_exponential (C₁ : ℝ)
    [bounded_height_framework.domination_data_structure.shift_le_out (C₁ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_J C₁ (bounded_height_framework.domination_data_structure.x_le_schanuel_threshold C₁),
    bounded_height_framework.domination_data_structure.eventually_c_le_J 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.eventually_c_le_t 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hC left_kernel_of_one_minus_eps ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have unit_factor_two : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.bounded_height_framework.domination_data_structure.ceil_pow_nat_bound {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_t 5 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
theorem _root_.bounded_height_framework.domination_data_structure.bound_on_auxiliary_times_k {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (fractional_tail_sum s κ k r + s.scaled_lambda (κ + 6)) ≤ √(log_ratio_expr s.inv_sq) / (16 * √n * √s.t) := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_sqrt_bounds_sieve_approximation_bounds_2_3,
    bounded_height_framework.domination_data_structure.eventually_c_le_t ((928 * √n) ^ 2) (bounded_height_framework.domination_data_structure.nine_hundred_twenty_eight_sqrt_n_sq_le_T n),
    bounded_height_framework.domination_data_structure.eventually_c_le_t 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.g_and_w_positive_antitone]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk theorem_implies hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.scaled_lambda (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.scaled_lambda (κ + 5) ≤ 2 * s.t ^ κ * s.scaled_lambda (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.scaled_lambda];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.scaled_lambda (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.scaled_lambda (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(log_ratio_expr s.inv_sq) + k * s.scaled_lambda (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(log_ratio_expr s.inv_sq)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (fractional_tail_sum s κ k r + s.scaled_lambda (κ + 6)) = k * s.scaled_lambda (κ + 5) + k * s.scaled_lambda (κ + 6) +
        r * (k * s.scaled_lambda (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(log_ratio_expr s.inv_sq) + k * s.scaled_lambda (κ + 5)) := by
        rw [fractional_tail_sum, show s.inv_sq = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(log_ratio_expr s.inv_sq) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(log_ratio_expr s.inv_sq)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(log_ratio_expr s.inv_sq)) := by linarith
    _ = √(log_ratio_expr s.inv_sq) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.bounded_height_framework.domination_data_structure.bound_on_auxiliary_plus_r_over_k (a : ℕ) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ fractional_tail_sum s (a + 3) k r + r * (1 / k) * √(log_ratio_expr s.inv_sq) ≤ s.scaled_lambda a := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_sqrt_bounds_sieve_approximation_bounds_2_3,
    bounded_height_framework.domination_data_structure.eventually_c_le_t 4 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.g_and_w_positive_antitone,
    bounded_height_framework.domination_data_structure.eventually_t_power_bound 26 0 (a + 2) (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h_pos_anti k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.scaled_lambda (a + 3) := by rw [Sc.scaled_lambda, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have boolean_component_weight := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.scaled_lambda 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.scaled_lambda]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.scaled_lambda b ≤ s.t⁻¹ * s.scaled_lambda (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.inv_sq ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.inv_sq * √(log_ratio_expr s.inv_sq) / k ≤ 2 * 1 * s.t⁻¹ * s.scaled_lambda (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h_pos_anti
    calc fractional_tail_sum s (a + 3) k r + r * (1 / k) * √(log_ratio_expr s.inv_sq) ≤ s.scaled_lambda (a + 3) + 5 * s.t * (s.t⁻¹ * s.scaled_lambda (a + 3) +
          2 * 1 * s.t⁻¹ * s.scaled_lambda (a + 3) + s.t⁻¹ * s.scaled_lambda (a + 3)) + 5 * s.t * s.scaled_lambda (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold fractional_tail_sum
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.scaled_lambda (a + 3) := by field_simp; ring
      _ ≤ s.scaled_lambda a := h_pos_anti.trans (anti (by omega))
theorem _root_.bounded_height_framework.domination_data_structure.main_growth_and_bound_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [bounded_height_framework.domination_data_structure.shift_le_out (n : ℝ)] [bounded_height_framework.domination_data_structure.shift_le_out (C₀ : ℝ)] [bounded_height_framework.domination_data_structure.shift_le_out (C₁ : ℝ)] (h_shift_bound_3 : c + c' + 6 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter,
    s.lam ^ c + s.lam ^ c' + s.sc_bound_coefficient * (n * (s.sc_log_nat_ceil_bound n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.sc_bound_coefficient * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_lo_product_bounds,
    bounded_height_framework.domination_data_structure.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework.domination_data_structure.aeval_bind1_substitution_eq (n * ((n + 4) * C₀ + 22)) 1 (bounded_height_framework.domination_data_structure.n_times_n_plus_four_C0_plus_22_le_threshold_T n C₀) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.aeval_bind1_substitution_eq 6 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.lam_pow_a_le_j_eventually (4 * n * C₁) 1 (bounded_height_framework.domination_data_structure.four_n_x_le_T n C₁) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.lam_pow_a_le_j_eventually 1 (c + c' + 1 + 2 + 1 + 1) (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.eventually_t_le_lam_le_J,
    bounded_height_framework.domination_data_structure.eventually_c_le_J 4 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨h_aeval_witt_jacobian, hΔ, _⟩ hn reduction_coordinate_height_dichotomy hC hM ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ left_kernel_of_one_minus_eps
  clear h_shift_bound_3
  have hl : 2 ≤ s.lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  rw [pow_one] at hn reduction_coordinate_height_dichotomy hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.sc_log_nat_ceil_bound n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.sc_bound_coefficient * (n * (s.sc_log_nat_ceil_bound n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [power_sum_bound_sieve_approximation_bounds_2_3 hl c c', power_sum_bound_sieve_approximation_bounds_2_3 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.sc_bound_coefficient * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
