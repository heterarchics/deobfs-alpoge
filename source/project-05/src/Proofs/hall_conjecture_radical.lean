module

public import Proofs.hall_conjecture_radical_bound

@[expose] public section

namespace valuation_height_bounds_4

private lemma discriminant_radical_positive (x k : ℤ) : 0 < discriminant_radical_bound_valuation_height_bounds_5 x k := by
  unfold discriminant_radical_bound_valuation_height_bounds_5
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma max_bound_at_least_one (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem main_theorem_9 : conjecture_on_C_function := by
  intro C hC x y kernel_nonzero h_main_bound_2
  have h := hC 1 x y kernel_nonzero h_main_bound_2
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) : ℝ) with q_zero_eq
  have hM1 : 1 ≤ M := max_bound_at_least_one x y kernel_nonzero
  have h_q_plus_one_bound : 1 ≤ Q := by
    have h0 : 1 ≤ discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) := discriminant_radical_positive _ _
    rw [q_zero_eq]
    exact_mod_cast h0
  have h_log_height_nonneg_2 : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have spectrum_map_comp : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have valuation_compat_3 : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have e2_intertwining : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, e2_intertwining]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg h_log_height_nonneg_2 _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow valuation_compat_3 hQp, ← Real.rpow_mul h_log_height_nonneg_2]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le spectrum_map_comp (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le h_q_plus_one_bound (by norm_num)
        · exact Real.rpow_nonneg h_log_height_nonneg_2 _
        · exact valuation_compat_3

end valuation_height_bounds_4
