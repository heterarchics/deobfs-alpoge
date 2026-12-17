import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.cardinality_exponential_bounds
open Fintype (card)

theorem card_bound_by_coordinate_projection {σ : Type} [Fintype σ] (S : Finset (σ → ℤ)) (B : ℕ)
    (h : ∀ i, (S.image fun p => p i).card ≤ B) : S.card ≤ B ^ card σ := by
  classical
  have hsub : S ⊆ Fintype.piFinset fun i => S.image fun p => p i := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hp
  calc S.card ≤ (Fintype.piFinset fun i => S.image fun p => p i).card := Finset.card_le_card hsub
    _ = ∏ i, (S.image fun p => p i).card := Fintype.card_piFinset _
    _ ≤ B ^ (Finset.univ : Finset σ).card := Finset.prod_le_pow_card _ _ _ fun i _ => h i
    _ = B ^ card σ := by rw [Finset.card_univ]

theorem pow_le_exp_mul {m : ℕ} {P c J : ℝ} (hm : m ≠ 0) (hP : 0 ≤ P) (hc : 0 < c)
    (left_kernel_of_one_minus_eps : ((2 * m).factorial : ℝ) * P * c ^ 2 ≤ J) : (P * J) ^ m ≤ Real.exp (J / c) := by
  have hF : (1 : ℝ) ≤ (2 * m).factorial :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  have hx : 0 ≤ J / c := div_nonneg j_squared_eq_neg_one hc.le
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (x := J / c) hx (2 * m))
  rw [le_div_iff₀ (by positivity)]
  have hPJ : 0 ≤ P * J := mul_nonneg hP j_squared_eq_neg_one
  have key : ((2 * m).factorial : ℝ) * (P * J) ≤ (J / c) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps j_squared_eq_neg_one]
  calc (P * J) ^ m * ((2 * m).factorial : ℝ) ≤ (P * J) ^ m * ((2 * m).factorial : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hF hm) (pow_nonneg hPJ _)
    _ = (((2 * m).factorial : ℝ) * (P * J)) ^ m := by ring
    _ ≤ ((J / c) ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) hPJ) key m
    _ = (J / c) ^ (2 * m) := by rw [← pow_mul]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.cardinality_exponential_bounds

end

end
