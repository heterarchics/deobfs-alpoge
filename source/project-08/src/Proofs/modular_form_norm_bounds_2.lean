module
public import Proofs.modular_form_height_bound
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Complex ModularForm
open UpperHalfPlane hiding I

private lemma norm_complex_exp_upper_half_plane (τ : ℍ) :
    ‖cexp (2 * Real.pi * I * τ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma exp_five_at_least_hundred : (100 : ℝ) ≤ Real.exp 5 := by
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (100 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5

private lemma exp_six_bounds_300_to_404 : (300 : ℝ) ≤ Real.exp 6 ∧ Real.exp 6 ≤ 404 := by
  have h : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  constructor
  · calc (300 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  · calc Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 6
      _ ≤ 404 := by norm_num

private lemma infinite_product_norm_lower_bound {q : ℂ} (hq : ‖q‖ ≤ 1 / 100) :
    97 / 98 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ := by
  have integral_valued_implies_bounded_denominator : ‖q‖ < 1 := by linarith
  have hP := (multipliable_one_sub_pow integral_valued_implies_bounded_denominator).hasProd
  have hS : HasSum (fun n : ℕ => ‖q‖ * ‖q‖ ^ n) (‖q‖ * (1 - ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg q) integral_valued_implies_bounded_denominator).mul_left ‖q‖
  have h_s_le_bound : ‖q‖ * (1 - ‖q‖)⁻¹ ≤ 1 / 99 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  have exp_nilpotent_intertiner : Real.exp (1 / 99) ≤ 99 / 98 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 99) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  refine ge_of_tendsto' ((continuous_norm.tendsto _).comp hP) fun s => ?_
  have h1 := s.norm_prod_one_add_sub_one_le (fun n : ℕ => -q ^ (n + 1))
  have h2 : ∑ i ∈ s, ‖-q ^ (i + 1)‖ ≤ ‖q‖ * (1 - ‖q‖)⁻¹ := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum s (fun _ _ => by positivity) hS)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_neg, norm_pow, pow_succ']
  have h3 : Real.exp (∑ i ∈ s, ‖-q ^ (i + 1)‖) ≤ 99 / 98 :=
    (Real.exp_le_exp.2 (h2.trans h_s_le_bound)).trans exp_nilpotent_intertiner
  have h4 := norm_sub_norm_le (1 : ℂ) (∏ i ∈ s, (1 + -q ^ (i + 1)))
  simp only [Function.comp_apply, ← sub_eq_add_neg] at h1 h4 ⊢
  rw [norm_sub_rev, norm_one] at h4
  linarith

private lemma discriminant_norm_lower_bound_modular_forms_eisenstein_galois (τ : ℍ) (h5 : 5 ≤ 2 * Real.pi * τ.im)
    (reduction_coordinate_height_dichotomy : 2 * Real.pi * τ.im ≤ 6) : 1 / 1000 ≤ ‖ModularForm.discriminant τ‖ := by
  set q : ℂ := Function.Periodic.qParam 1 τ with hq_def
  have h_approx_2 : q = cexp (2 * Real.pi * I * τ) := by simp [hq_def, Function.Periodic.qParam]
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by rw [h_approx_2, norm_complex_exp_upper_half_plane]
  have h_norm_le : ‖q‖ ≤ 1 / 100 := by
    rw [hq]
    calc Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) exp_five_at_least_hundred
  have norm_q_lower : 1 / 404 ≤ ‖q‖ := by
    rw [hq]
    calc (1 : ℝ) / 404 ≤ (Real.exp 6)⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.exp_pos 6) exp_six_bounds_300_to_404.2
      _ = Real.exp (-6) := (Real.exp_neg 6).symm
      _ ≤ Real.exp (-2 * Real.pi * τ.im) := Real.exp_le_exp.2 (by linarith)
  have integral_valued_implies_bounded_denominator : ‖q‖ < 1 := by linarith
  have hP := infinite_product_norm_lower_bound h_norm_le
  rw [discriminant_eq_q_prod]
  show 1 / 1000 ≤ ‖q * ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24‖
  rw [(multipliable_one_sub_pow integral_valued_implies_bounded_denominator).tprod_pow, norm_mul, norm_pow]
  have h_sq_le_pow4 : (97 / 98 : ℝ) ^ 24 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 24 :=
    pow_le_pow_left₀ (by norm_num) hP 24
  calc (1 : ℝ) / 1000 ≤ 1 / 404 * (97 / 98) ^ 24 := by norm_num
    _ ≤ ‖q‖ * ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ^ 24 :=
        mul_le_mul norm_q_lower h_sq_le_pow4 (by positivity) (norm_nonneg _)

private lemma sigma_three_growth_bound (n : ℕ) : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ 16 ^ n := by
  have ha := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
  have hb : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hc : (n + 1) ^ 4 ≤ 16 ^ n :=
    calc (n + 1) ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left hb 4
      _ = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact_mod_cast ha.trans hc

private lemma E4_norm_lower_bound_modular_forms_eisenstein_galois (τ : ℍ) (hw : ‖cexp (2 * Real.pi * I * τ)‖ ≤ 1 / 300) :
    1 / 10 ≤ ‖ModularForm.E₄ τ‖ := by
  have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) τ
  have hB : bernoulli 4 = -1 / 30 := by decide +kernel
  set w := cexp (2 * Real.pi * I * τ) with h_w_def_2
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hr : 16 * ‖w‖ < 1 := by linarith
  have hsum : ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ)‖ ≤
      ‖w‖ * (1 - 16 * ‖w‖)⁻¹ := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (ArithmeticFunction.sigma 3 n : ℂ) * w ^ (n : ℤ))]
    refine tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left ‖w‖) fun n => ?_
    rw [norm_mul, zpow_natCast, norm_pow, Complex.norm_natCast, mul_pow, pow_succ, mul_comm _ ‖w‖,
      ← mul_assoc, mul_comm (ArithmeticFunction.sigma 3 (n + 1) : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sigma_three_growth_bound n) (by positivity)) hw0
  have hbound : ‖w‖ * (1 - 16 * ‖w‖)⁻¹ ≤ 1 / 284 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    linarith
  have h_k_exists_2 : ModularForm.E₄ τ = 1 + 240 *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ) := by
    rw [show ModularForm.E₄ τ = E (by norm_num : 3 ≤ 4) τ from rfl, hE, hB]
    norm_num
  rw [h_k_exists_2]
  have h1 := norm_sub_norm_le (1 : ℂ) (-(240 *
      ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * w ^ ((n : ℕ) : ℤ)))
  have norm_240 : ‖(240 : ℂ)‖ = 240 := by norm_num
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_one, norm_240] at h1
  linarith

public theorem modular_form_discriminant_or_e4_lower_bound : discriminant_or_e4_lower_bound := by
  intro τ hτ
  have hy := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hasFDeriv_im_of_hasDerivAt := τ.im_pos
  have hpi := Real.pi_gt_three
  by_cases reduction_coordinate_height_dichotomy : 2 * Real.pi * τ.im ≤ 6
  · have h5 : 5 ≤ 2 * Real.pi * τ.im := by nlinarith
    exact (discriminant_norm_lower_bound_modular_forms_eisenstein_galois τ h5 reduction_coordinate_height_dichotomy).trans      (le_max_left _ _)
  · have hw : ‖cexp (2 * Real.pi * I * τ)‖ ≤ 1 / 300 := by
      rw [norm_complex_exp_upper_half_plane]
      calc Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
        _ ≤ 1 / 300 := by rw [one_div]; exact inv_anti₀ (by norm_num) exp_six_bounds_300_to_404.1
    have hE := E4_norm_lower_bound_modular_forms_eisenstein_galois τ hw
    have h3 : (1 / 10 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
    refine le_trans ?_ (le_max_right _ _)
    norm_num at h3 ⊢
    exact h3

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
