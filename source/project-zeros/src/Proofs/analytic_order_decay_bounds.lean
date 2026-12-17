module
public import Proofs.analytic_order_sum_bounds
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.iterate_step_gap_bounds.step_function_submodule_bounds

theorem formula_weighted_analytic_order_sum_bounds {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    average_gap 1 0 om i = (fin_pred 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ fin_pred 1 om i := by
    cases i with
    | zero => rw [base_case_weighted_analytic_order_sum_bounds_3]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [average_gap, scaled_error_bound_gamma, error_bound_no_gamma, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def difference_sequence (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => fold_list 1 0 N k - fold_list 1 0 N (k + 1)

theorem difference_sequence_nonneg (N k : ℕ) : 0 ≤ difference_sequence N k := by
  cases k with
  | zero => simp [difference_sequence]
  | succ k => exact sub_nonneg.2 (antitone_in_i le_rfl N (Nat.le_succ k))

theorem difference_sequence_recurrence (N k : ℕ) :
    difference_sequence (N + 1) (k + 1) = (difference_sequence N k + 2 * difference_sequence N (k + 1) + difference_sequence N (k + 1 + 1)) / 4 := by
  have hn := nonneg_iterate_step_gap_bounds 1 0 N
  simp only [difference_sequence, succ_step_weighted_analytic_order_sum_bounds_2]
  rw [formula_weighted_analytic_order_sum_bounds hn, formula_weighted_analytic_order_sum_bounds hn, succ_step_weighted_analytic_order_sum_bounds_3]
  cases k with
  | zero => simp only [difference_sequence, base_case_weighted_analytic_order_sum_bounds_3]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [difference_sequence, succ_step_weighted_analytic_order_sum_bounds_3]; ring

def decay_factor_weighted_analytic_order_sum_bounds (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def quadratic_weight_formula (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def combined_bound_expression (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - decay_factor_weighted_analytic_order_sum_bounds L ^ N * quadratic_weight_formula L k / ((L : ℝ) + 1)

theorem decay_factor_nonneg (L : ℕ) : 0 ≤ decay_factor_weighted_analytic_order_sum_bounds L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [decay_factor_weighted_analytic_order_sum_bounds, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem nonneg_weighted_analytic_order_sum_bounds_2 {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ quadratic_weight_formula L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem upper_bound_weighted_analytic_order_sum_bounds (L k : ℕ) : 4 * quadratic_weight_formula L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [quadratic_weight_formula]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem recurrence_weighted_analytic_order_sum_bounds (L k : ℕ) : quadratic_weight_formula L k + 2 * quadratic_weight_formula L (k + 1) + quadratic_weight_formula L (k + 1 + 1) = 4 * quadratic_weight_formula L (k + 1) - 2 := by
  simp only [quadratic_weight_formula]; push_cast; ring

theorem shift_inequality (L N k : ℕ) : decay_factor_weighted_analytic_order_sum_bounds L ^ N * (quadratic_weight_formula L (k + 1) - 1 / 2) ≤ decay_factor_weighted_analytic_order_sum_bounds L ^ (N + 1) * quadratic_weight_formula L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * quadratic_weight_formula L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [upper_bound_weighted_analytic_order_sum_bounds L (k + 1)]
  have hr : decay_factor_weighted_analytic_order_sum_bounds L * quadratic_weight_formula L (k + 1) = quadratic_weight_formula L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * quadratic_weight_formula L (k + 1) := by
    unfold decay_factor_weighted_analytic_order_sum_bounds; ring
  have hp := pow_nonneg (decay_factor_nonneg L) N
  calc decay_factor_weighted_analytic_order_sum_bounds L ^ N * (quadratic_weight_formula L (k + 1) - 1 / 2) ≤ decay_factor_weighted_analytic_order_sum_bounds L ^ N * (decay_factor_weighted_analytic_order_sum_bounds L * quadratic_weight_formula L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = decay_factor_weighted_analytic_order_sum_bounds L ^ (N + 1) * quadratic_weight_formula L (k + 1) := by rw [pow_succ]; ring

theorem le_weighted_analytic_order_sum_bounds (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : combined_bound_expression L N k ≤ difference_sequence N k := by
  have l_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have complexification_tensor_lift : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (nonneg_weighted_analytic_order_sum_bounds_2 hk) complexification_tensor_lift.le
      simp only [combined_bound_expression, difference_sequence, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ quadratic_weight_formula L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ complexification_tensor_lift, one_sub_div l_pos.ne', div_mul_eq_mul_div, div_le_iff₀ l_pos]
        simp only [quadratic_weight_formula]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) l_pos.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : difference_sequence 0 (k + 1) = 0 := by simp [difference_sequence, zero_base_density_concentration_iteration]
      rw [hg]
      simp only [combined_bound_expression, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (decay_factor_nonneg L) (N + 1)) (nonneg_weighted_analytic_order_sum_bounds_2 (Nat.zero_le (L + 1))))
        complexification_tensor_lift.le
      simp only [combined_bound_expression, difference_sequence, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with algebra_map_mem_2 | algebra_map_mem_2
      · have i0 := ih k (by omega)
        have i_two_ge_one := ih (k + 1) (by omega)
        have alpha_plus_three_le_two_pow_i_two := ih (k + 1 + 1) (by omega)
        have avg : (combined_bound_expression L N k + 2 * combined_bound_expression L N (k + 1) + combined_bound_expression L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - decay_factor_weighted_analytic_order_sum_bounds L ^ N * (quadratic_weight_formula L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := recurrence_weighted_analytic_order_sum_bounds L k
          simp only [combined_bound_expression]
          push_cast
          linear_combination (-(decay_factor_weighted_analytic_order_sum_bounds L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (shift_inequality L N k) complexification_tensor_lift.le
        rw [difference_sequence_recurrence]
        simp only [combined_bound_expression]
        linarith
      · have stability_witness : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) algebra_map_mem_2
        have hw : quadratic_weight_formula L (k + 1) = 0 := by simp only [quadratic_weight_formula]; push_cast; rw [stability_witness]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ l_pos]; push_cast; linarith
        have := difference_sequence_nonneg (N + 1) (k        + 1)
        simp only [combined_bound_expression, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem power_bound_weighted_analytic_order_sum_bounds (L : ℕ) : decay_factor_weighted_analytic_order_sum_bounds L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : decay_factor_weighted_analytic_order_sum_bounds L = 1 - x := rfl
  have h_descent_approx : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have omega1_relation : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have h_pow_bound_24 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have H_product_rule : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [h_descent_approx]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h_pow_bound_24 (pow_nonneg (by linarith) _)
    _ ≤ 1 := H_product_rule

theorem consecutive_gap (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ fold_list 1 0 ((4 * j + 2) ^ 3) i - fold_list 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := le_weighted_analytic_order_sum_bounds (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : difference_sequence ((4 * j + 2) ^ 3) (i + 1) = fold_list 1 0 ((4 * j + 2) ^ 3) i - fold_list 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [combined_bound_expression]
  have hb := power_bound_weighted_analytic_order_sum_bounds (4 * j)
  have hp := pow_nonneg (decay_factor_nonneg (4 * j)) ((4 * j + 2) ^ 3)
  have hw := upper_bound_weighted_analytic_order_sum_bounds (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := decay_factor_weighted_analytic_order_sum_bounds (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := quadratic_weight_formula (4 * j) (i + 1) with h_w_def_2
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end additive_combinatorics_sieve.iterate_step_gap_bounds.step_function_submodule_bounds
