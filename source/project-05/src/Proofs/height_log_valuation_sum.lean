import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace infinite_place_height_identity

variable {F : Type} [Field F] [NumberField F]

theorem sum_of_log_valuations_equals_height (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = place_weight_place_norm_weight_bound y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold place_weight_place_norm_weight_bound
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_valuation_additive_identity (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end infinite_place_height_identity

open infinite_place_height_identity in
theorem trivial_identity_placeholder_2 : infinite_place_height_identity := by
  intro h_log_norm_identity F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [h_log_norm_identity F x y hy, ← sum_of_log_valuations_equals_height y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_valuation_additive_identity w _ _ hy']

end bounded_height_framework.height_bound_framework
