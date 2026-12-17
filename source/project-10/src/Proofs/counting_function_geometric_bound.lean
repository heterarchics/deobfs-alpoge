module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Real

private theorem counting_function_at_one_equals_one (f : ℕ → ℤ → ℤ → ℕ) : counting_function_weierstrass_curve_modular_arithmetic f 1 = 1 := by
  simp [counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range, global_sign, global_weight]

private theorem q_pow_five_lower_bound {q : ℝ} (hq : 1 ≤ q) (h : 5 ≤ q ^ 36) :
    6 / 5 ≤ q ^ 5 := by
  by_contra! hlt
  have zero_character_bounded_denominator : 0 ≤ q := zero_le_one.trans hq
  have six_fifths_q_le_pow5 : q ≤ 6 / 5 := (le_self_pow₀ hq (by norm_num)).trans hlt.le
  have : q ^ 36 ≤ (6 / 5) ^ 7 * (6 / 5) :=
    calc q ^ 36 = (q ^ 5) ^ 7 * q := by ring
      _ ≤ (6 / 5) ^ 7 * (6 / 5) := by gcongr
  norm_num at this
  linarith

private theorem geometric_series_bound_weierstrass_curve_modular_arithmetic {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 5 / 6) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
  have hr : r < 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j ≤ ∑' j, r ^ j :=
        Summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j) (summable_geometric_of_lt_one h0 hr)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0 hr
    _ ≤ 6 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem main_theorem_15 : prop_implication_b_weierstrass_curve_modular_arithmetic := by
  intro hcoeff h_coeff_3 f p hp p_ge_five
  obtain ⟨hc1, h_pair_elim⟩ := hcoeff f p hp p_ge_five
  obtain ⟨hd, hsum, -⟩ := h_coeff_3 p p_ge_five
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨?_, fun E => ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, counting_function_at_one_equals_one,
      hc1, h_pair_elim]
    convert hsum using 1
    ring
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 36)
  have integral_valued_implies_bounded_denominator : 1 ≤ q := one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have zero_character_bounded_denominator : 0 < q := zero_lt_one.trans_le integral_valued_implies_bounded_denominator
  have pow_le_base (n : ℕ) : (p : ℝ) ^ ((1 : ℝ) / 36 * n) = q ^ n := rpow_mul_natCast hp0 _ n
  have hpq : (p : ℝ) = q ^ 36 := by rw [← pow_le_base]; norm_num
  have h_inv_weight_sq (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = q ^ e := (rpow_pow_comm hp0 _ e).symm
  have homogeneous_scaling_identity (k : ℕ) : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (q ^ 30) ^ k := by
    rw [← rpow_pow_comm hp0, ← pow_le_base]
    norm_num
  have h_aux_3 : (p : ℝ) ^ (-(13 : ℝ) / 12) = (q ^ 39)⁻¹ := by
    rw [← pow_le_base, ← rpow_neg hp0]
    norm_num
  have hr0 : 0 ≤ (q ^ 5)⁻¹ := by positivity
  have hr1 : (q ^ 5)⁻¹ ≤ 5 / 6 :=
    calc (q ^ 5)⁻¹ ≤ (6 / 5)⁻¹ :=
          inv_anti₀ (by norm_num) (q_pow_five_lower_bound integral_valued_implies_bounded_denominator (by rw [← hpq]; exact_mod_cast p_ge_five))
      _ = 5 / 6 := by norm_num
  have house_zero_eq_zero_house_function_and_theta_polynomials : |counting_function_weierstrass_curve_modular_arithmetic f (p ^ 0)| * q ^ 0 = 1 := by simp [counting_function_at_one_equals_one]
  have house_one_le_one_house_function_and_theta_polynomials : |counting_function_weierstrass_curve_modular_arithmetic f (p ^ (0 + 1))| * q ^ (0 + 1) ≤ (q ^ 39)⁻¹ := by
    rw [zero_add, pow_one, pow_one, hc1, hpq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc 1 / (q ^ 36) ^ 2 * q = (q ^ 39 * q ^ 32)⁻¹ := by field_simp
      _ ≤ (q ^ 39)⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ integral_valued_implies_bounded_denominator))
  have htwo : |counting_function_weierstrass_curve_modular_arithmetic f (p ^ (0 + 1 + 1))| * q ^ (0 + 1 + 1) = 0 := by
    have h := h_pair_elim 0
    simp only [explicit_error_bound_term, ↓reduceIte, zero_mul] at h
    simp [h]
  have log_height_bound (j : ℕ) : |counting_function_weierstrass_curve_modular_arithmetic f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by
    obtain ⟨moller_character_formula, moller_column_decomposition⟩ := hd (j + 1)
    rw [hpq] at moller_column_decomposition
    rw [h_pair_elim, homogeneous_scaling_identity, abs_of_nonneg (mul_nonneg moller_character_formula (pow_nonneg (pow_nonneg zero_character_bounded_denominator.le _) _))]
    calc explicit_error_bound_term p (j + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1)
        ≤ 3 / (q ^ 36) ^ (j + 1 + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1) := by gcongr
      _ = 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
  have htail : ∑ j ∈ Finset.range E, |counting_function_weierstrass_curve_modular_arithmetic f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      18 * (q ^ 39)⁻¹ :=
    calc _ ≤ ∑ j ∈ Finset.range E, 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ => log_height_bound j
      _ = 3 * (q ^ 39)⁻¹ * ∑ j ∈ Finset.range E, (q ^ 5)⁻¹ ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 * (q ^ 39)⁻¹ * 6 := by gcongr; exact geometric_series_bound_weierstrass_curve_modular_arithmetic hr0 hr1 E
      _ = 18 * (q ^ 39)⁻¹ := by ring
  rw [h_aux_3]
  simp_rw [h_inv_weight_sq]
  calc ∑ e ∈ Finset.range E, |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * q ^ e
      ≤ ∑ e ∈ Finset.range (E + 1 + 1 + 1), |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * q ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun e _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg zero_character_bounded_denominator.le e)
    _ ≤ 18 * (q ^ 39)⁻¹ + 0 + (q ^ 39)⁻¹ + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        exact add_le_add (add_le_add (add_le_add htail htwo.le) house_one_le_one_house_function_and_theta_polynomials) house_zero_eq_zero_house_function_and_theta_polynomials.le
    _ ≤ 1 + 20 * (q ^ 39)⁻¹ := by
        have : 0 ≤ (q ^ 39)⁻¹ := by positivity
        linarith

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
