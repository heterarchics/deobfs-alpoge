module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Real

private theorem counting_function_at_one_equals_one (f : ℕ → ℤ → ℤ → ℕ) : counting_function_weierstrass_curve_modular_arithmetic f 1 = 1 := by
  simp [counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range, global_sign, global_weight]

private theorem power_neg_five_over_36_bound {x : ℝ} (hx : 2 ≤ x) : x ^ (-(5 : ℝ) / 36) ≤ 23 / 25 := by
  have hx0 : 0 < x := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 36 ≠ 0)).1 ?_
  rw [← rpow_mul_natCast hx0.le]
  norm_num
  exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 5)).trans (by norm_num)

theorem prop_implication_c_holds : prop_implication_c_weierstrass_curve_modular_arithmetic := by
  intro hc f p hp
  obtain ⟨hc1, hk, hb, h0⟩ := hc f p hp
  have hp2 : (2 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hsum : Summable (density_contribution_at_k f p) := by
    refine .of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num : -(1 : ℝ) / 6 < 0))).mul_left
        ((p : ℝ) ^ 12))
    rw [← rpow_mul_natCast hp0.le]
    convert (hb k).2 using 3
    ring
  refine ⟨?_, hsum.tsum_pos (fun k ↦ (hb k).1) 0 h0, fun E ↦ ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ, counting_function_at_one_equals_one, hc1, hk, total_density_at_p] using hsum.hasSum
  set r : ℝ := (p : ℝ) ^ (-(5 : ℝ) / 36) with hr
  have house_pow_le_pow_house (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = p ^ ((e : ℝ) / 36) := by
    rw [← rpow_natCast, ← rpow_mul hp0.le]
    ring_nf
  have hasFDeriv_re_of_hasDerivAt (e : ℕ) : (p : ℝ) ^ 13 * r ^ e = p ^ (13 - 5 * (e : ℝ) / 36) := by
    rw [hr, ← rpow_mul_natCast hp0.le, ← rpow_natCast, ← rpow_add hp0]
    ring_nf
  have log_height_bound (e : ℕ) :
      |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤ p ^ 13 * r ^ e := by
    rw [house_pow_le_pow_house, hasFDeriv_re_of_hasDerivAt]
    match e with
    | 0 =>
      rw [pow_zero, counting_function_at_one_equals_one, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | 1 =>
      rw [pow_one, hc1, abs_neg, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | k + 2 =>
      rw [hk, abs_of_nonneg (hb k).1]
      calc density_contribution_at_k f p k * (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 36)
          ≤ p ^ 12 * p ^ (-(k : ℝ) / 6) * p ^ (((k + 2 : ℕ) : ℝ) / 36) := by
            gcongr
            exact (hb k).2
        _ = p ^ (12 + -(k : ℝ) / 6 + ((k + 2 : ℕ) : ℝ) / 36) := by
            rw [rpow_add hp0, rpow_add hp0, rpow_ofNat]
        _ ≤ p ^ (13 - 5 * ((k + 2 : ℕ) : ℝ) / 36) :=
            rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
  calc ∑ e ∈ Finset.range E, |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36)
      ≤ ∑ e ∈ Finset.range E, (p : ℝ) ^ 13 * r ^ e := Finset.sum_le_sum fun e _ ↦ log_height_bound e
    _ = p ^ 13 * ∑ e ∈ Finset.Ico 0 E, r ^ e := by rw [← Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ p ^ 13 * (r ^ 0 / (1 - r)) := by
      gcongr
      exact geom_sum_Ico_le_of_lt_one (by positivity) (by linarith [power_neg_five_over_36_bound hp2])
    _ ≤ p ^ 13 * (25 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [pow_zero, div_le_iff₀ (by linarith [power_neg_five_over_36_bound hp2])]
      linarith [power_neg_five_over_36_bound hp2]
    _ ≤ p ^ 17 := by rcases hp with rfl | rfl <;> norm_num

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
