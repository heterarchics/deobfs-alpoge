import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma sign_as_complex_multiplicative (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sign_as_complex (a * b) = sign_as_complex a * sign_as_complex b := by
  unfold sign_as_complex
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma sign_as_complex_squared_eq_one (r : ℝ) : sign_as_complex r * sign_as_complex r = 1 := by
  unfold sign_as_complex
  split_ifs <;> norm_num

private lemma sign_as_complex_norm_eq_one (r : ℝ) : ‖sign_as_complex r‖ = 1 := by
  unfold sign_as_complex
  split_ifs <;> simp

theorem real_place_product_multiplicative (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : real_place_product A (x * y) = real_place_product A x * real_place_product A y := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact sign_as_complex_multiplicative _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem sign_product_self_eq_one (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    real_place_product A x * real_place_product A x = 1 := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => sign_as_complex_squared_eq_one _

theorem sign_product_norm_eq_one (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖real_place_product A x‖ = 1 := by
  unfold real_place_product
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => sign_as_complex_norm_eq_one _

theorem real_place_product_empty_eq_one (x : K) : real_place_product (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [real_place_product]

end mellin_transform_zeta

end invariant_function_structure
