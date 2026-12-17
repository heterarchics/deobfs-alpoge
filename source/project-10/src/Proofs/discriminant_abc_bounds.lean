module
public import Proofs.abc_quality_growth_bound

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

private theorem discriminant_lower_bound_abc_discriminant_gcd_2 (A B : ℤ) :
    max_cubic_quadratic A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (elliptic_curve_discriminant A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem discriminant_upper_bound_abc_discriminant_gcd (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (elliptic_curve_discriminant A B).natAbs ≤
      31 * max_cubic_quadratic A B := by
  have hA : A.natAbs ^ 3 ≤ max_cubic_quadratic A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ max_cubic_quadratic A B := le_max_right _ _
  have hD : (elliptic_curve_discriminant A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem product_abs_le_discriminant_pow_5_6 (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (max_cubic_quadratic A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ max_cubic_quadratic A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ max_cubic_quadratic A B := by exact_mod_cast le_max_right _ _
  have reduction_coordinate_height_dichotomy : ((max_cubic_quadratic A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (max_cubic_quadratic A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (max_cubic_quadratic A B : ℝ) ^ 2 * (max_cubic_quadratic A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [reduction_coordinate_height_dichotomy]; ring

theorem abc_triple_implies_real_bound_abc_discriminant_gcd_3 : abc_triple_implies_real_bound_abc_discriminant_gcd_2 := by
  intro hT hR A B h_main_bound_2 hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have delta_bound_hypothesis := hR A B h_main_bound_2 hA hB hD
  set c := (reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2
  have hH : max_cubic_quadratic A B ≤ c * discriminant_gcd A B := hg ▸ discriminant_lower_bound_abc_discriminant_gcd_2 A B
  have pow_g_plus_one_pos : 0 < discriminant_gcd A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c pow_g_plus_one_pos).trans (hg ▸ discriminant_upper_bound_abc_discriminant_gcd A B)⟩
  have logHeight_nat_bound : radical_diophantine_approximation_height_bounds ((reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * c) * coprime_large_prime_product A B * max_cubic_quadratic A B ≤
      constant_2_12_3_14 * large_prime_factor_product A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ delta_bound_hypothesis
  have hpos : (0 : ℝ) < max_cubic_quadratic A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (constant_2_12_3_14 * large_prime_factor_product A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast logHeight_nat_bound
    _ = constant_2_12_3_14 * large_prime_factor_product A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_abs_le_discriminant_pow_5_6 A B) (by positivity)

end valuation_height_bounds_4.abc_discriminant_gcd
