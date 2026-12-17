module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


theorem fourth_root_floor_lower_bound {p : ℕ} (hp : 10 ^ 40 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - 10 ^ 8 := by
  set x : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hx
  have h_bound_63 : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ 40) ^ (1 / 4 : ℝ) := by
    rw [show (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 10) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have height_bounds_5 : (10 : ℝ) ^ 10 ≤ x := by
    rw [h_bound_63, hx]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by norm_num)
  have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  norm_num at height_bounds_5 ⊢
  linarith

end valuation_height_bounds_4.entropy_structure
