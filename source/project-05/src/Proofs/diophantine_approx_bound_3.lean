module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

private theorem real_pow_mul_pow_eq_pow_mul {y : ℝ} (hy : 0 ≤ y) (e : ℝ) : (y ^ e) ^ 4 = y ^ (4 * e) := by
  rw [← Real.rpow_mul_natCast hy, mul_comm]; norm_num

theorem diophantine_approximation_bound_valuation_height_bounds_5_3 {K : ℝ} (hK : 0 < K)
    (hM : mahler_measure_bound_statement (1 / 4) K) {k : ℕ} (hk : 1 ≤ k)
    (h_log_le_sub_one_2 : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine lt_of_not_ge fun hle => ?_
  have h := hM 3 2 k q le_rfl (by norm_num) (by norm_num) hk
  push_cast at h
  have hx := abs_nonneg (((3 : ℝ) / 2) ^ k - q)
  have h4 := pow_le_pow_left₀ (by positivity)
    (h.trans (Real.rpow_le_rpow hx hle (by norm_num))) 4
  rw [div_pow, mul_pow, real_pow_mul_pow_eq_pow_mul (by positivity), real_pow_mul_pow_eq_pow_mul (by positivity),
    real_pow_mul_pow_eq_pow_mul (by positivity), show (4 : ℝ) * -(k * (1 / 4)) = -k by ring,
    show (4 : ℝ) * (1 + 1 / 4) = (5 : ℕ) by norm_num, Real.rpow_neg (by norm_num)] at h4
  simp only [Real.rpow_natCast] at h4
  rw [div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (by positivity)] at h4
  have fiber_product_construction : ((1024 : ℝ) / 729) ^ k * (((3 : ℝ) / 4) ^ k) ^ 5 * 3 ^ k = 1 := by
    rw [← pow_mul, mul_comm k 5, pow_mul, ← mul_pow, ← mul_pow]; norm_num
  refine h_log_le_sub_one_2.not_ge ?_
  calc ((1024 : ℝ) / 729) ^ k = (1024 / 729) ^ k * 1 := (mul_one _).symm
    _ ≤ (1024 / 729) ^ k * (((3 / 4) ^ k) ^ 5 * (K ^ 4 * (2 * 3 * 2) ^ 5) * 3 ^ k) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = K ^ 4 * 12 ^ 5 * ((1024 / 729) ^ k * ((3 / 4) ^ k) ^ 5 * 3 ^ k) := by ring
    _ = K ^ 4 * 12 ^ 5 := by rw [fiber_product_construction, mul_one]

theorem positive_K_implies_main_proposition : positive_K_irrational_approx_implies_three_halves_bound := by
  rintro ⟨K, hK, hM⟩
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (K ^ 4 * 12 ^ 5) (by norm_num : (1 : ℝ) < 1024 / 729)
  exact ⟨k₀ + 1, fun k hk => diophantine_approximation_bound_valuation_height_bounds_5_3 hK hM (by omega)
    (hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

end valuation_height_bounds_4
