module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

private theorem rational_reciprocal_inequality {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem egyptian_fraction_bound_valuation_height_bounds_5_3 {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have zero_character_bounded_denominator : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain integral_valued_implies_bounded_denominator | norm_inv_two_rat_le_one := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using rational_reciprocal_inequality (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using rational_reciprocal_inequality (m := 2) (by norm_num) norm_inv_two_rat_le_one
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using rational_reciprocal_inequality (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using rational_reciprocal_inequality (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem egyptian_fraction_bound_main : egyptian_fraction_bound_valuation_height_bounds_5_2 := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have zero_character_bounded_denominator : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have valuation_bound_abs_norm_power {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using rational_reciprocal_inequality (m := 7) (by norm_num) hn
  obtain le_or_gt_case | le_or_gt_case := le_or_gt 7 r
  · linarith [egyptian_fraction_bound_valuation_height_bounds_5_3 hp hq (by linarith), valuation_bound_abs_norm_power le_or_gt_case]
  obtain coeff_le_scaled | coeff_le_scaled := le_or_gt 7 q
  · linarith [egyptian_fraction_bound_valuation_height_bounds_5_3 hp hr (by linarith), valuation_bound_abs_norm_power coeff_le_scaled]
  obtain h_nonneg_4 | h_nonneg_4 := le_or_gt 7 p
  · linarith [egyptian_fraction_bound_valuation_height_bounds_5_3 hq hr (by linarith), valuation_bound_abs_norm_power h_nonneg_4]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end valuation_height_bounds_4
