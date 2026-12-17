module

public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem radical_triple_product_inequality (h_closed_bound : radical_submultiplicative_properties) (term_zudnvw : perfect_power_bound)
    {n : ℕ} (h0 : def_squarefree n) (h1 : def_squarefree (n + 1)) (h2 : def_squarefree (n + 2)) :
    radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, house_pow_le_pow_house, -, -⟩ := h_closed_bound
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ radical_diophantine_approximation_height_bounds n * radical_diophantine_approximation_height_bounds (n + 2) * radical_diophantine_approximation_height_bounds (n + 1) := by
    rw [one_mul]
    calc radical_diophantine_approximation_height_bounds (n * (n + 2) * (n + 1) ^ 2) ≤ radical_diophantine_approximation_height_bounds (n * (n + 2)) * radical_diophantine_approximation_height_bounds ((n + 1) ^ 2) := hmul _ _
      _ ≤ radical_diophantine_approximation_height_bounds n * radical_diophantine_approximation_height_bounds (n + 2) * radical_diophantine_approximation_height_bounds (n + 1) := by
        rw [house_pow_le_pow_house _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (radical_diophantine_approximation_height_bounds n * radical_diophantine_approximation_height_bounds (n + 2) * radical_diophantine_approximation_height_bounds (n + 1)) ^ 2 := Nat.pow_le_pow_left delta_bound_hypothesis 2
    _ = radical_diophantine_approximation_height_bounds n ^ 2 * radical_diophantine_approximation_height_bounds (n + 2) ^ 2 * radical_diophantine_approximation_height_bounds (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (term_zudnvw 2 n h0) (term_zudnvw 2 _ h2)) (term_zudnvw 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem epsilon_one_sixth_implies_consecutive_triple_bound : prop_one_sixth_epsilon_implies_conclusion_e := by
  intro h_closed_bound term_zudnvw K habc n h0 h1 h2
  have hR := radical_triple_product_inequality h_closed_bound term_zudnvw h0 h1 h2
  have h_abc_apply := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have v_le_bound_expr : ((n : ℝ) + 1) ^ 2 ≤
      K * (radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast h_abc_apply
  have hcast : (radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := radical_diophantine_approximation_height_bounds (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have h_s_eq : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have h_divisibility_cond : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := v_le_bound_expr.trans (mul_le_mul_of_nonneg_left h_s_eq hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) h_divisibility_cond 4

end valuation_height_bounds_4
