module
public import Proofs.height_discriminant_bounds

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module

theorem discriminant_ratio_monotone : discriminant_ratio_monotone_statement := by
  intro F L _ _ _ _ _
  have h_aux_3 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_g_bound_2 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have finrank_mul_eq : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have discr_abs_eq : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_aux_3]
    push_cast
    ring
  have h_log_discr : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [discr_abs_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have log_bound_3 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have finrank_pos_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_g_bound_2
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [h_log_discr, finrank_mul_eq]
  push_cast
  rw [div_le_div_iff₀ finrank_pos_4 (mul_pos finrank_pos_4 hn')]
  nlinarith [mul_nonneg log_bound_3 finrank_pos_4.le]

end bounded_height_framework_2.gaussian_theta_transformations
