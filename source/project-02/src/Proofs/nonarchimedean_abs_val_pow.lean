import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace abs_val_pow_namespace

def nonarchimedean_abs_val_pow (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue dual_algebraic_closure_Q ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (frame_derivative_formula x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem nonarchimedean_abs_val_pow_apply (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : dual_algebraic_closure_Q) : nonarchimedean_abs_val_pow v frame_derivative_formula s hs x = v x ^ s := rfl

end abs_val_pow_namespace

theorem abs_val_pow_namespace : place_lift_to_absolute_value_alias_prop := by
  intro F _ _ _ v l hA
  obtain ⟨frame_derivative_formula, t, ht, v_eval_ratio_eq⟩ := hA
  refine ⟨abs_val_pow_namespace.nonarchimedean_abs_val_pow v frame_derivative_formula t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [abs_val_pow_namespace.nonarchimedean_abs_val_pow_apply, v_eval_ratio_eq a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [abs_val_pow_namespace.nonarchimedean_abs_val_pow_apply]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
