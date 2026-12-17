module
public import Proofs.root_separation_bound

public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial bounded_height_framework.squarefree_gap_density

namespace real_pow_decomposition

private theorem real_pow_decomposition_2 {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end real_pow_decomposition

open real_pow_decomposition in
theorem bunyakovsky_property_equal_sums_powers_main_2 : real_pow_decomposition := by
  intro h_bound_47 h_intro_57 R h_adjoin_norm_bound f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have h_k_pos : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have h_k_le_d : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (product_over_prime_subset S k : ℝ) * (radical_diophantine_approximation_height_bounds k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((radical_diophantine_approximation_height_bounds k * product_over_prime_subset S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (h_bound_47 S k h_k_pos)
    rw [mul_comm]
    calc (radical_diophantine_approximation_height_bounds k : ℝ) * product_over_prime_subset S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [h_k_le_d]; exact h_intro_57 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := h_adjoin_norm_bound f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ product_over_prime_subset S k := by positivity
  have key : (product_over_prime_subset S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (scaled_linear_bound_equal_sums_powers_main R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (product_over_prime_subset S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (product_over_prime_subset S k : ℝ) * ((R f.natDegree H j : ℝ) * (radical_diophantine_approximation_height_bounds k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((product_over_prime_subset S k : ℝ) * (radical_diophantine_approximation_height_bounds k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (scaled_linear_bound_equal_sums_powers_main R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [real_pow_decomposition_2 hx f.natDegree δ, scaled_linear_bound_equal_sums_powers_main]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
