module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.log_exponential_growth_bounds

theorem log_bound_exp {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem pow_two_as_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem pow_bound_exp {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact log_bound_exp (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem ceiling_lower_bounds {a₁ A x_threshold : ℝ} {K c₀ c : ℕ} (c_plus_eps_pos : 0 < x_threshold) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈x_threshold⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + x_threshold + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈x_threshold⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have imaginary_part_inequality : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_chart_smooth_injective : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have le_ceil_bound_2 : x_threshold ≤ (⌈x_threshold⌉₊ : ℝ) := Nat.le_ceil _
  have c0_nonneg : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have zero_character_bounded_denominator : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have integral_valued_implies_bounded_denominator : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right imaginary_part_inequality c0_nonneg
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem log_growth_bounds {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have l_x_prime_eq : 1 ≤ Real.log x := by
    have pow_k_eq_16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨l_x_prime_eq, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) l_x_prime_eq; linarith⟩

theorem log_interval_chain {ϑ M x : ℝ} {n : ℕ} (h_threshold_pos : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (eval_rename_sum_inr_eq_aeval_map : M ≤ x ^ ϑ) (bounded_rational_projection_from_linear_map : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have struct_factor_bound_def : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨quadratic_form_real_part_nonnegativity, eval_rename_sum_inr_eq_aeval_map.trans hn1, hnx, struct_factor_bound_def, bounded_rational_projection_from_linear_map.trans struct_factor_bound_def, Real.log_le_log quadratic_form_real_part_nonnegativity hnx⟩

theorem negative_power_identities {x_threshold : ℝ} {n : ℕ} (c_plus_eps_pos : 0 < x_threshold) (quadratic_form_real_part_nonnegativity : (0 : ℝ) < n) (hL : Real.log 10 / x_threshold ≤ Real.log n) :
    ((n : ℝ) ^ (-x_threshold))⁻¹ = (n : ℝ) ^ x_threshold ∧ 0 < (n : ℝ) ^ (-x_threshold) ∧
      Real.log ((n : ℝ) ^ (-x_threshold))⁻¹ = x_threshold * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-x_threshold))⁻¹ ∧ (n : ℝ) ^ (-x_threshold) ≤ 1 / 10 := by
  have h_eps_inv_mul : ((n : ℝ) ^ (-x_threshold))⁻¹ = (n : ℝ) ^ x_threshold := by rw [Real.rpow_neg quadratic_form_real_part_nonnegativity.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-x_threshold) := Real.rpow_pos_of_pos quadratic_form_real_part_nonnegativity _
  have h_nonneg_product_6 : Real.log ((n : ℝ) ^ (-x_threshold))⁻¹ = x_threshold * Real.log n := by rw [h_eps_inv_mul, Real.log_rpow quadratic_form_real_part_nonnegativity]
  have eps_le_tenth : 10 ≤ ((n : ℝ) ^ (-x_threshold))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-x_threshold))⁻¹ := by
      rw [h_nonneg_product_6]; rw [div_le_iff₀ c_plus_eps_pos] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨h_eps_inv_mul, hε0, h_nonneg_product_6, eps_le_tenth, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem ceiling_log_bound {ε x_threshold x : ℝ} {n : ℕ} (quadratic_form_real_part_nonnegativity : (0 : ℝ) < n) (hε0 : 0 < ε) (eps_le_tenth : 10 ≤ ε⁻¹)
    (h_nonneg_product_6 : Real.log ε⁻¹ = x_threshold * Real.log n) (struct_factor_bound_def : 1 ≤ Real.log n) (hx : 16 ≤ x) (eps_bound_sum : ε⁻¹ ≤ x ^ x_threshold) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * x_threshold + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * x_threshold + 1) := by
  have hx0 : 0 < x := by linarith
  have h_inv_pos : 0 < ε⁻¹ := inv_pos.2 hε0
  have h_kappa_prop_2 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have pow_sq_le_kappa : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have h_kappa_ge_one : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have h_softplus_cont_diff : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨h_kappa_ge_one, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) quadratic_form_real_part_nonnegativity) (mul_le_mul_of_nonneg_right h_softplus_cont_diff quadratic_form_real_part_nonnegativity.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_inv_pos 2)).ne' quadratic_form_real_part_nonnegativity.ne', Real.log_mul (by norm_num) (pow_pos h_inv_pos 2).ne',
      Real.log_pow, h_nonneg_product_6] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * x_threshold) = (x ^ x_threshold) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * x_threshold) := by rw [e];   exact pow_le_pow_left₀ h_inv_pos.le eps_bound_sum 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * x_threshold) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem ceil_log2_mul_log2_bounds {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end spectral_character_approximation.Base.log_exponential_growth_bounds
