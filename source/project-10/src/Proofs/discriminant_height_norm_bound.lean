module
public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private lemma discriminant_nat_abs_upper_bound (A B : ℤ) : (elliptic_curve_discriminant A B).natAbs ≤ 31 * max_cubic_quadratic A B := by
  have hA : A.natAbs ^ 3 ≤ max_cubic_quadratic A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ max_cubic_quadratic A B := le_max_right _ _
  calc (elliptic_curve_discriminant A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * max_cubic_quadratic A B := by omega

private lemma rational_num_den_bound (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem height_norm_inequality_result : height_norm_inequality := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ max_cubic_quadratic A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (rational_num_den_bound _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := discriminant_nat_abs_upper_bound A B
    omega

end valuation_height_bounds_4.abc_discriminant_gcd
