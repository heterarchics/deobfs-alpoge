module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open diophantine_approximation_height_bounds

private theorem height_rat_le_bound (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, height_invariant_under_extension, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem height_rational_characterization_algebraic_height_bounds_2_3 : height_rational_characterization_algebraic_height_bounds_2_2 := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [height_rat_le_bound]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (prop_rational_bounded_by_g.height_bounded_iff_mul_height_le.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [prop_rational_bounded_by_g.height_bounded_iff_mul_height_le, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end valuation_height_bounds_4.algebraic_height_bounds
