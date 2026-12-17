module
public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Asymptotics Filter

theorem level_lowering_main : prop_implication_counting_asymptotic := by
  intro hpos h_factorization_4
  obtain ⟨C, hC⟩ := h_factorization_4 (1 / 6480) (by norm_num)
  refine ⟨hpos, fun X => ?_, ?_⟩
  · rcases le_total 1 X with hX | hX
    · exact (hC X hX).1
    · exact (hC 1 le_rfl).1.subset fun κ ⟨E, hE, hΔ, hN⟩ => ⟨E, hE, hΔ, hN.trans hX⟩
  · have h_cont : (fun X : ℝ => X ^ (-(1 / 6480 : ℝ))) =o[atTop] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_rpow_neg_atTop (by norm_num))
    have hbound : (fun X : ℝ => ((bounded_conductor_set X).ncard : ℝ) -
        E_product_special * X ^ ((5 : ℝ) / 6)) =O[atTop]
        fun X : ℝ => X ^ (-(1 / 6480 : ℝ)) * X ^ ((5 : ℝ) / 6) := by
      refine IsBigO.of_bound C ((eventually_ge_atTop 1).mono fun X hX => ?_)
      have h_log_height_nonneg_2 : 0 < X := zero_lt_one.trans_le hX
      have he : -(1 / 6480 : ℝ) + 5 / 6 = 5 / 6 - 1 / 3240 + 1 / 6480 := by norm_num
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.rpow_add h_log_height_nonneg_2, he,
        abs_of_pos (Real.rpow_pos_of_pos h_log_height_nonneg_2 _)]
      exact (hC X hX).2
    exact hbound.trans_isLittleO <| by
      simpa only [one_mul] using
        (h_cont.mul_isBigO (isBigO_refl (fun X : ℝ => X ^ ((5 : ℝ) / 6)) atTop)).const_mul_right
          hpos.ne'

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
