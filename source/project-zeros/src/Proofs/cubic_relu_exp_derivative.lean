module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

noncomputable def cubic_relu_of_one_minus_exp (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def derivative_cubic_relu_exp (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem has_deriv_at_max_zero_cubed (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have kernel_nonzero_2 : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2
    · have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2 using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne kernel_nonzero_2 (by fun_prop) (by fun_prop)
  · exact kernel_nonzero_2 z hz

theorem has_deriv_at_cubic_relu_exp (T v : ℝ) : HasDerivAt (cubic_relu_of_one_minus_exp T) (derivative_cubic_relu_exp T v) v := by
  have opaque_X_property_from_group_data : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((has_deriv_at_max_zero_cubed _).comp v opaque_X_property_from_group_data).const_mul 4 using 1
  · ext w
    simp [cubic_relu_of_one_minus_exp, Function.comp]
  · simp only [derivative_cubic_relu_exp]
    ring

theorem continuous_cubic_relu_exp (T : ℝ) : Continuous (cubic_relu_of_one_minus_exp T) := by
  unfold cubic_relu_of_one_minus_exp
  fun_prop

theorem continuous_derivative_cubic_relu_exp (T : ℝ) : Continuous (derivative_cubic_relu_exp T) := by
  unfold derivative_cubic_relu_exp
  fun_prop

theorem cubic_relu_exp_eq_zero_when_v_le_T {T v : ℝ} (h : v ≤ T) : cubic_relu_of_one_minus_exp T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [cubic_relu_of_one_minus_exp, max_eq_right h1]

theorem derivative_cubic_relu_exp_eq_zero_when_v_le_T {T v : ℝ} (h : v ≤ T) : derivative_cubic_relu_exp T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [derivative_cubic_relu_exp, max_eq_right h1]

theorem max_one_minus_exp_between_zero_and_one (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem cubic_relu_exp_bounded_by_four (T v : ℝ) : 0 ≤ cubic_relu_of_one_minus_exp T v ∧ cubic_relu_of_one_minus_exp T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := max_one_minus_exp_between_zero_and_one T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold cubic_relu_of_one_minus_exp; positivity, by unfold cubic_relu_of_one_minus_exp; linarith⟩

theorem derivative_cubic_relu_exp_upper_bound (T v : ℝ) :
    0 ≤ derivative_cubic_relu_exp T v ∧ derivative_cubic_relu_exp T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := max_one_minus_exp_between_zero_and_one T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold derivative_cubic_relu_exp; positivity, ?_⟩
  unfold derivative_cubic_relu_exp
  nlinarith

theorem cubic_relu_exp_monotone_difference_bound {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v ∧ cubic_relu_of_one_minus_exp t v - cubic_relu_of_one_minus_exp t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have corollary_Q : 0 ≤ b := le_max_right _ _
  have imaginary_part_inequality : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have h_poly_ineq_5 : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ corollary_Q hba 3
  simp only [cubic_relu_of_one_minus_exp]
  constructor <;> nlinarith

theorem cubic_relu_exp_shift_invariance (T u : ℝ) : cubic_relu_of_one_minus_exp T (u + T) = cubic_relu_of_one_minus_exp 0 u := by
  simp only [cubic_relu_of_one_minus_exp]
  ring_nf

theorem derivative_cubic_relu_exp_shift_invariance (T u : ℝ) : derivative_cubic_relu_exp T (u + T) = derivative_cubic_relu_exp 0 u := by
  simp only [derivative_cubic_relu_exp]
  ring_nf

end additive_combinatorics_sieve
