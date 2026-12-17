module

public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem uniform_existence_implies_conclusion_instance : prop_uniform_existence_implies_conclusion_o := by
  intro hB δ hδ
  set ε : ℝ := min (δ / 3) (1 / 5)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεδ : ε ≤ δ / 3 := min_le_left _ _
  have h_frac_lt_five : ε ≤ 1 / 5 := min_le_right _ _
  obtain ⟨K, hK⟩ := hB ε hε
  have hM : 0 < max K 1 := lt_max_of_lt_right one_pos
  set c : ℝ := (max K 1)⁻¹
  have hc0 : 0 < c := inv_pos.mpr hM
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  refine ⟨c, hc0, fun x y hxy => ?_⟩
  have hk : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hxy
  have from_membership : (1 : ℝ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  rcases eq_or_ne x 0 with rfl | hx
  · calc c * |((0 : ℤ) : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ 1 * 1 := by
          gcongr
          simpa using Real.zero_rpow_le_one ((1 : ℝ) / 2 - δ)
      _ ≤ _ := by simpa using from_membership
  have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  rcases eq_or_ne y 0 with rfl | hy
  · calc c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ 1 * |(x : ℝ)| ^ (3 : ℝ) := by
          gcongr
          linarith
      _ = _ := by
          rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          push_cast
          simp [abs_pow]
  have h := hK 1 1 x y 3 2 one_ne_zero one_ne_zero hx hy (by norm_num) (by norm_num)
    (by simpa using hk)
  have delta_bound_hypothesis : def_abs_int_to_nat 1 = 1 := by simp [def_abs_int_to_nat, radical_diophantine_approximation_height_bounds]
  simp only [Int.cast_one, one_mul, delta_bound_hypothesis, Nat.cast_one] at h
  set t : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|
  set a : ℝ := |(x : ℝ)|
  have ha0 : 0 ≤ a := abs_nonneg _
  set e : ℝ := 1 - (1 + ε) * ((1 : ℝ) / ((3 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ)) with e_def
  have he : e = 1 / 6 - 5 / 6 * ε := by rw [e_def]; push_cast; ring
  have he0 : 0 ≤ e := by rw [he]; linarith
  have h_extra_50 : a ^ (3 * e) ≤ K * t ^ (1 + ε) := by
    refine le_trans ?_ h
    rw [Real.rpow_mul ha0, show a ^ (3 : ℝ) = |(x : ℝ)| ^ 3 by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow (by positivity) (by rw [abs_pow]; exact le_max_left _ _) he0
  have exp_nilpotent_intertiner : ((1 : ℝ) / 2 - δ) * (1 + ε) ≤ 3 * e := by
    rw [he]; nlinarith [mul_pos hδ hε]
  have height_of_finite_family_nonneg : 0 ≤ t := abs_nonneg _
  rw [← Real.rpow_le_rpow_iff (by positivity) height_of_finite_family_nonneg (by linarith : (0 : ℝ) < 1 + ε),
    Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul ha0]
  calc c ^ (1 + ε) * a ^ (((1 : ℝ) / 2 - δ) * (1 + ε)) ≤ c * a ^ (3 * e) := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    _ ≤ c * (K * t ^ (1 + ε)) := by gcongr
    _ = c * K * t ^ (1 + ε) := by ring
    _ ≤ 1 * t ^ (1 + ε) := by
        gcongr
        calc c * K ≤ c * max K 1 := by gcongr; exact le_max_left _ _
          _ = 1 := inv_mul_cancel₀ hM.ne'
    _ = t ^ (1 + ε) := one_mul _

end valuation_height_bounds_4
