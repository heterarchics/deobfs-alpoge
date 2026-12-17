module
public import Proofs.computable_height_bound_params

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace auxiliary_quantity_lower_bound

theorem log_exponential_bound_param_identity (r H A : ℕ) :
    Real.log (exponential_bound_param r H A) =
      (16 * r * (A + 1) : ℝ) * (Real.log 3 + Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)) := by
  have hP : (((r + 1) * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((exponential_bound_param r H A : ℕ) : ℝ) =
      (3 * (((r + 1) * (H + 1) : ℕ) : ℝ)) ^ (16 * r * (A + 1)) := by
    simp only [exponential_bound_param]
    push_cast
    ring
  rw [hcast, Real.log_pow, Real.log_mul (by norm_num) hP]
  push_cast
  ring

theorem log_three_gt_one_logarithm_bound_param_identities : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_product_nonneg_logarithm_bound_param_identities (r H : ℕ) : 0 ≤ Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) := by
  apply Real.log_nonneg
  have : (1 : ℕ) ≤ (r + 1) * (H + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

end auxiliary_quantity_lower_bound

open auxiliary_quantity_lower_bound in
theorem auxiliary_quantity_lower_bound_holds : auxiliary_quantity_lower_bound := by
  intro r H A hr
  rw [log_exponential_bound_param_identity]
  have h3 := log_three_gt_one_logarithm_bound_param_identities
  have hP := log_product_nonneg_logarithm_bound_param_identities r H
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := by positivity
  set pade_approximation_main := Real.log 3
  set direct_sum_preserves_structure := Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)
  set L2 := Real.log 2
  constructor
  · nlinarith [mul_nonneg hA hP, mul_nonneg (mul_nonneg hA hP) (sub_nonneg.mpr hr'),
      mul_nonneg hA (sub_nonneg.mpr hr'), mul_le_mul_of_nonneg_left h3.le (mul_nonneg (by linarith : (0:ℝ) ≤ r) hA),
      mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ 0.7 - L2),
      mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < pade_approximation_main)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr hr'), mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ pade_approximation_main + direct_sum_preserves_structure),
      mul_le_mul_of_nonneg_left h3.le (by linarith : (0:ℝ) ≤ r)]

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
