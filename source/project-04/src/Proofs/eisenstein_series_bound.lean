module
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma poly_four_le_six_pow_n (n : ℕ) : ((n : ℝ) + 2) ^ 4 ≤ 16 * 6 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have coefficients_realizable_as_mvpolynomials : 6 * ((n : ℝ) + 2) ^ 4 - ((n : ℝ) + 1 + 2) ^ 4 =
        5 * (n : ℝ) ^ 4 + 36 * (n : ℝ) ^ 3 + 90 * (n : ℝ) ^ 2 + 84 * n + 15 := by ring
    have reduce_polynomial_identity_to_S : ((n : ℝ) + 1 + 2) ^ 4 ≤ 6 * ((n : ℝ) + 2) ^ 4 := by
      have : 0 ≤ 5 * (n : ℝ) ^ 4 + 36 * (n : ℝ) ^ 3 + 90 * (n : ℝ) ^ 2 + 84 * n + 15 := by
        positivity
      linarith
    push_cast
    calc ((n : ℝ) + 1 + 2) ^ 4 ≤ 6 * ((n : ℝ) + 2) ^ 4 := reduce_polynomial_identity_to_S
      _ ≤ 6 * (16 * 6 ^ n) := by gcongr
      _ = 16 * 6 ^ (n + 1) := by ring

private lemma sigma3_series_norm_bound (q : ℂ) (hq : ‖q‖ ≤ 1 / 20)
    (hs : Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1)) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1)‖ ≤
      ‖q‖ + 23 * ‖q‖ ^ 2 := by
  have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
  rw [hs.tsum_eq_zero_add]
  have h_sum_bound_14 : HasSum (fun n : ℕ ↦ 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ n)
      (16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have htail : ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1 + 1) : ℂ) * q ^ (n + 1 + 1)‖ ≤
      16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹ := by
    refine tsum_of_norm_bounded h_sum_bound_14 fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hσ : (ArithmeticFunction.sigma 3 (n + 1 + 1) : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
      have h := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1 + 1)
      have h' : ((ArithmeticFunction.sigma 3 (n + 1 + 1) : ℕ) : ℝ) ≤
          (((n + 1 + 1) ^ (3 + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    calc (ArithmeticFunction.sigma 3 (n + 1 + 1) : ℝ) * ‖q‖ ^ (n + 1 + 1)
        ≤ ((n : ℝ) + 2) ^ 4 * ‖q‖ ^ (n + 1 + 1) := by gcongr
      _ ≤ 16 * 6 ^ n * ‖q‖ ^ (n + 1 + 1) := by gcongr; exact poly_four_le_six_pow_n n
      _ = 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ n := by ring
  have first_map_eq : ‖(ArithmeticFunction.sigma 3 (0 + 1) : ℂ) * q ^ (0 + 1)‖ = ‖q‖ := by simp
  have h_norm_bound_13 : 16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹ ≤ 23 * ‖q‖ ^ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg ‖q‖) (by linarith : (0 : ℝ) ≤ 7 - 138 * ‖q‖)]
  calc _ ≤ ‖(ArithmeticFunction.sigma 3 (0 + 1) : ℂ) * q ^ (0 + 1)‖ +
        ‖∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1 + 1) : ℂ) * q ^ (n + 1 + 1)‖ :=
        norm_add_le _ _
    _ ≤ ‖q‖ + 23 * ‖q‖ ^ 2 := by rw [first_map_eq]; linarith

private lemma e4_minus_one_qseries (τ : ℍ) :
    ModularForm.E₄ τ - 1 = 240 * ∑' n : ℕ,
      (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * Complex.I * τ) ^ (n + 1) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  simp_rw [zpow_natCast] at h
  rw [tsum_pnat_eq_tsum_succ (f := fun n ↦
    (ArithmeticFunction.sigma (4 - 1) n : ℂ) * cexp (2 * π * Complex.I * τ) ^ n)] at h
  rw [show ModularForm.E₄ τ = ModularForm.E (by norm_num : 3 ≤ 4) τ from rfl, h, hb]
  norm_num

private lemma e4_minus_one_norm_bound (τ : ℍ) (hq : ‖cexp (2 * π * Complex.I * τ)‖ ≤ 1 / 20) :
    ‖ModularForm.E₄ τ - 1‖ ≤
      240 * (‖cexp (2 * π * Complex.I * τ)‖ + 23 * ‖cexp (2 * π * Complex.I * τ)‖ ^ 2) := by
  have hs : Summable fun n : ℕ ↦
      (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * Complex.I * τ) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4)
      (by norm_num) τ)
  rw [e4_minus_one_qseries, norm_mul, show ‖(240 : ℂ)‖ = 240 by norm_num]
  gcongr
  exact sigma3_series_norm_bound _ hq hs

private lemma exp_imaginary_norm (τ : ℍ) :
    ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma exp_neg_three_le_one_twentieth : Real.exp (-3) ≤ 1 / 20 := by
  have he : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  rw [Real.exp_one_pow] at he
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  norm_num at he ⊢
  linarith

theorem e4_norm_bound_large_im (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) : ‖ModularForm.E₄ τ‖ ≤ 30 := by
  have hr : ‖cexp (2 * π * Complex.I * τ)‖ ≤ 1 / 20 := by
    rw [exp_imaginary_norm]
    refine (Real.exp_le_exp.2 ?_).trans exp_neg_three_le_one_twentieth
    nlinarith [Real.pi_gt_three]
  have h := e4_minus_one_norm_bound τ hr
  have hr0 := norm_nonneg (cexp (2 * π * Complex.I * τ))
  have h1 : ‖ModularForm.E₄ τ‖ ≤ ‖ModularForm.E₄ τ - 1‖ + 1 := by
    simpa using norm_le_norm_sub_add (ModularForm.E₄ τ) 1
  nlinarith

theorem e4_minus_one_bound (τ : ℍ) (hτ : 2 ≤ τ.im) : ‖ModularForm.E₄ τ - 1‖ ≤ 1 / 2 := by
  have h12 : Real.exp (-12) ≤ (1 / 20) ^ 4 := by
    rw [show (-12 : ℝ) = ((4 : ℕ) : ℝ) * (-3) by norm_num, Real.exp_nat_mul]
    gcongr
    exact exp_neg_three_le_one_twentieth
  have hr : ‖cexp (2 * π * Complex.I * τ)‖ ≤ (1 / 20) ^ 4 := by
    rw [exp_imaginary_norm]
    refine (Real.exp_le_exp.2 ?_).trans h12
    nlinarith [Real.pi_gt_three]
  have h := e4_minus_one_norm_bound τ (hr.trans (by norm_num))
  have hr0 := norm_nonneg (cexp (2 * π * Complex.I * τ))
  nlinarith

end valuation_height_bounds_4
