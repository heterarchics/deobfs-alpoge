module
public import Proofs.adjacent_pair_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace abc_power_bound_establishment

private lemma base_case_cube_power_free_at_one (k : ℕ) : def_kth_power_free k 1 :=
  ⟨Nat.one_pos, fun _ hl hdvd => absurd hdvd hl.not_dvd_one⟩

private lemma arithmetic_identity :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (3 : ℕ) + 1 / (2 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma arithmetic_identity_2 :
    (1 - (1 + 1 / 10) * ((1 : ℝ) / (2 : ℕ) + 1 / (3 : ℕ) + 1 / (100 : ℕ))) = 217 / 3000 := by
  norm_num

private lemma power_bound_to_linear {K n : ℕ} (h : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K) : n ≤ (K + 1) ^ 14 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h1 : (n : ℝ) ≤ ((K : ℝ) + 1) ^ (14 : ℕ) := by
    calc (n : ℝ) = ((n : ℝ) ^ (217 / 3000 : ℝ)) ^ ((217 / 3000 : ℝ)⁻¹) :=
          (Real.rpow_rpow_inv h0 (by norm_num)).symm
      _ ≤ ((K : ℝ) + 1) ^ ((217 / 3000 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ ((K : ℝ) + 1) ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
      _ = ((K : ℝ) + 1) ^ (14 : ℕ) := by norm_cast
  exact_mod_cast h1

private lemma power_bound_establishment {K : ℝ} (hK : generalized_abc_linear (1 / 10) K) {n : ℕ}
    (hn : def_squarefree n) (hm : def_kth_power_free 3 (n + 1)) : (n : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have pow_pow_pos : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((n + 1 : ℕ) : ℤ) (n : ℤ) 1 3 2 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pow_pow_pos) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hm) (by rw [Int.natAbs_natCast]; exact hn)
    (by simpa using base_case_cube_power_free_at_one 100) (by push_cast; ring)
  have hM : (n : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((n + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((n : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_trans (le_max_left _ _) (le_max_right _ _))
    push_cast
    rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [arithmetic_identity, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

private lemma power_bound_establishment_shifted {K : ℝ} (hK : generalized_abc_linear (1 / 10) K) {m : ℕ}
    (hn : def_squarefree (m + 1)) (hm : def_kth_power_free 3 m) : ((m + 1 : ℕ) : ℝ) ^ (217 / 3000 : ℝ) ≤ K := by
  have hpos : (m : ℤ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have pow_pow_pos : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 1 ((m + 1 : ℕ) : ℤ) (m : ℤ) 1 2 3 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pow_pow_pos) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hn) (by rw [Int.natAbs_natCast]; exact hm)
    (by simpa using base_case_cube_power_free_at_one 100) (by push_cast; ring)
  have hM : ((m + 1 : ℕ) : ℝ) ≤ max |((1 : ℤ) : ℝ) * (((m + 1 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((m : ℤ) : ℝ)| |((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) = 1 := by norm_num
  rw [arithmetic_identity_2, hC, mul_one] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

end abc_power_bound_establishment

open abc_power_bound_establishment in
theorem adjacent_pair_bound_main_result : abc_power_bound_establishment := by
  intro K hK n m hn hm hnm
  rcases hnm with rfl | rfl
  · exact power_bound_to_linear (power_bound_establishment hK hn hm)
  · exact power_bound_to_linear (power_bound_establishment_shifted hK hn hm)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
