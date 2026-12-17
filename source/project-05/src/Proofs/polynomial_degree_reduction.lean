module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

private noncomputable def derivative_like_transform (P : ℤ[X]) : ℤ[X] :=
  (X + C (-P.coeff (P.natDegree - 1))) ^ P.natDegree - X ^ P.natDegree +
    ∑ i ∈ Finset.range P.natDegree, C (P.coeff i * (P.natDegree : ℤ) ^ (P.natDegree - i) *
      P.leadingCoeff ^ (P.natDegree - 1 - i)) * (X + C (-P.coeff (P.natDegree - 1))) ^ i

private theorem transform_degree_bound (P : ℤ[X]) (hP : 2 ≤ P.natDegree) :
    (derivative_like_transform P).natDegree ≤ P.natDegree - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  simp only [derivative_like_transform, coeff_add, coeff_sub, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, coeff_X_pow]
  set d := P.natDegree
  rcases (show N = d - 1 ∨ d ≤ N by omega) with rfl | hN
  · rw [Finset.sum_eq_single (d - 1), Nat.choose_symm (by omega), show d - (d - 1) = 1 by omega]
    · simp [show d - 1 ≠ d by omega]
    · intro i hi kernel_nonzero
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
      simp
    · simp [show 0 < d by omega]
  · rw [Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]; simp]
    rcases hN.eq_or_lt with rfl | hN
    · simp
    · simp [Nat.choose_eq_zero_of_lt hN, hN.ne']

theorem polynomial_shift_decomposition_instance : polynomial_shift_decomposition := by
  intro P hP
  refine ⟨derivative_like_transform P, transform_degree_bound P hP, fun x => ?_⟩
  simp only [derivative_like_transform, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul]
  set d := P.natDegree
  set a := P.leadingCoeff
  have key : ∀ i ∈ Finset.range d, (d : ℤ) ^ d * a ^ (d - 1) * (P.coeff i * x ^ i) =
      P.coeff i * d ^ (d - i) * a ^ (d - 1 - i) * (d * a * x) ^ i := by
    intro i hi
    have hi : i < d := Finset.mem_range.1 hi
    have hdi : (d : ℤ) ^ d = d ^ (d - i) * d ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
    have hai : a ^ (d - 1) = a ^ (d - 1 - i) * a ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hdi, hai]
    ring
  have ha : a ^ (d - 1) * a = a ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [add_neg_cancel_right, eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum,
    Finset.sum_congr rfl key, coeff_natDegree]
  linear_combination (d : ℤ) ^ d * x ^ d * ha

end valuation_height_bounds_4
