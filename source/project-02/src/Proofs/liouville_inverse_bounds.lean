module
public import Proofs.liouville_transcendence

@[expose] public section

noncomputable section



namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem liouville2_fract_lower_bound : (1 / 4 : ℝ) ≤ Int.fract (liouvilleNumber 2) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hL := LiouvilleNumber.partialSum_add_remainder hm 2
  have hpos := LiouvilleNumber.remainder_pos hm 2
  have hlt := LiouvilleNumber.remainder_lt 2 (m := (2 : ℝ)) le_rfl
  have hS : LiouvilleNumber.partialSum 2 2 = 5 / 4 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hS] at hL
  norm_num [Nat.factorial] at hlt
  have hfl : ⌊liouvilleNumber 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]
  push_cast
  linarith

theorem inverse_difference_upper_bound {D j k : ℕ} (hj : j ≤ D) (hk : k ≤ D) (hjk : j ≠ k) :
    ‖(pair_index_to_nat j - pair_index_to_nat k)⁻¹‖ ≤ 4 * ((D : ℝ) + 1) ^ 2 := by
  set τ := Int.fract (liouvilleNumber 2) with hτ
  have h_scaling_4 : (1 / 4 : ℝ) ≤ τ := liouville2_fract_lower_bound
  have g_nonzero_tau : (0 : ℝ) < τ := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have from_membership : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : pair_index_to_nat j - pair_index_to_nat k = ((τ * ((k : ℝ) - j) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [pair_index_to_nat, ← hτ, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hkj : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    have : (k : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs this
    exact_mod_cast h1
  have h_j_le_degree : (j : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_degree_eq_4 : (k : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  rw [hsub, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos g_nonzero_tau,
    abs_of_pos (mul_pos hj1 from_membership), inv_div]
  have hden : (0 : ℝ) < τ * |(k : ℝ) - j| := mul_pos g_nonzero_tau (by linarith)
  rw [div_le_iff₀ hden]
  calc ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
        mul_le_mul h_j_le_degree h_degree_eq_4 from_membership.le (by positivity)
    _ = 4 * ((D : ℝ) + 1) ^ 2 * (1 / 4) * 1 := by ring
    _ ≤ 4 * ((D : ℝ) + 1) ^ 2 * (τ * |(k : ℝ) - j|) := by
        rw [mul_assoc (4 * ((D : ℝ) + 1) ^ 2)]
        gcongr

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
