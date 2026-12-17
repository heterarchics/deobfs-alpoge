import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_integral_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

theorem zeta_function_difference_bound (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
  have preimage_in_domain : ρ ≠ 0 := by
    intro h0; rw [h0] at hρ; norm_num at hρ
  have h_deriv : ρ ≠ -1 := by
    intro h0; rw [h0] at hρ; norm_num at hρ
  have rho_cont_diff : ρ + 1 ≠ 0 := by
    intro h0; exact h_deriv (eq_neg_of_add_eq_zero_left h0)
  have hD : ρ * (ρ + 1) ≠ 0 := mul_ne_zero preimage_in_domain rho_cont_diff
  have h_neg_mem : 0 < ‖ρ‖ := norm_pos_iff.mpr preimage_in_domain
  have h_rho_re_eq : (ρ + 1).re = 3 / 2 := by simp [hρ]; norm_num
  have exp_norm_squared_eq_one : ‖ρ‖ ≤ ‖ρ + 1‖ := by
    have h2 : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]; norm_num
    nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]
  have h_n_le_d : ‖ρ‖ ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul, sq]; exact mul_le_mul_of_nonneg_left exp_norm_squared_eq_one h_neg_mem.le
  have norm_pos_product : 0 < ‖ρ * (ρ + 1)‖ := norm_pos_iff.mpr hD
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + h := by linarith
  set P : ℂ := ((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1) with hP
  have hdiff : Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ =
      (h : ℂ) * (1 - (2 : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)) + P / (ρ * (ρ + 1)) := by
    rw [Core.zeta_integral_explicit_formula (x + h) (by linarith) ρ preimage_in_domain h_deriv, Core.zeta_integral_explicit_formula x hx ρ preimage_in_domain h_deriv,
      ← sub_div, ← add_div, hP]
    congr 1
    push_cast
    ring
  have two_pow_bound : ‖(2 : ℂ) ^ (ρ + 1)‖ ≤ 3 := by
    have : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [← this, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), h_rho_re_eq]
    have hnn : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith
  have hA : ‖(h : ℂ) * (1 - (2 : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))‖ ≤ h * (4 / ‖ρ * (ρ + 1)‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    apply div_le_div_of_nonneg_right _ norm_pos_product.le
    calc ‖1 - (2 : ℂ) ^ (ρ + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 3 := by rw [norm_one]; linarith
      _ = 4 := by norm_num
  have hsq : √(x + h) = (x + h) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
  have hB1 : ‖P / (ρ * (ρ + 1))‖ ≤ h * (√(x + h) * (1 / ‖ρ‖)) := by
    have hint : ∫ t in x..(x + h), (t : ℂ) ^ ρ = P / (ρ + 1) := by
      rw [integral_cpow (Or.inl (by rw [hρ]; norm_num)), hP]
    have hPe : P = (ρ + 1) * ∫ t in x..(x + h), (t : ℂ) ^ ρ := by
      rw [hint]; field_simp
    have hI : ‖∫ t in x..(x + h), (t : ℂ) ^ ρ‖ ≤ √(x + h) * |x + h - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have height_of_finite_family_nonneg : 0 < t := by linarith [ht.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos height_of_finite_family_nonneg, hρ, hsq]
      exact Real.rpow_le_rpow height_of_finite_family_nonneg.le ht.2 (by norm_num)
    have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
    rw [habs] at hI
    rw [hPe, mul_comm ρ, ← div_div, mul_div_cancel_left₀ _ rho_cont_diff, norm_div]
    rw [mul_one_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h_neg_mem.le
    linarith
  have etale_lifting_3 : ‖P / (ρ * (ρ + 1))‖ ≤ h * (√(x + h) * (2 * (x + h) / h / ‖ρ‖ ^ 2)) := by
    have house_pow_le_pow_house : (x + h) ^ ((3 : ℝ) / 2) = (x + h) * √(x + h) := by
      rw [hsq, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hxh, Real.rpow_one]
    have h_find_spec_3 : ‖P‖ ≤ 2 * ((x + h) * √(x + h)) := by
      rw [hP]
      calc ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ (ρ + 1)‖ + ‖(x : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
        _ = (x + h) ^ ((3 : ℝ) / 2) + x ^ ((3 : ℝ) / 2) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
            h_rho_re_eq]
        _ ≤ (x + h) ^ ((3 : ℝ) / 2) + (x + h) ^ ((3 : ℝ) / 2) := by
          gcongr
          linarith
        _ = 2 * ((x + h) * √(x + h)) := by rw [house_pow_le_pow_house]; ring
    have heq : h * (√(x + h) * (2 * (x + h) / h / ‖ρ‖ ^ 2)) =
        2 * ((x + h) * √(x + h)) / ‖ρ‖ ^ 2 := by
      field_simp
    rw [heq, norm_div]
    calc ‖P‖ / ‖ρ * (ρ + 1)‖ ≤ 2 * ((x + h) * √(x + h)) / ‖ρ * (ρ + 1)‖ :=
          div_le_div_of_nonneg_right h_find_spec_3 norm_pos_product.le
      _ ≤ 2 * ((x + h) * √(x + h)) / ‖ρ‖ ^ 2 := by
          apply div_le_div_of_nonneg_left _ (by positivity) h_n_le_d
          positivity
  have hB : ‖P / (ρ * (ρ + 1))‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2)) := by
    rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_min_of_nonneg _ _ hh.le]
    exact le_min hB1 etale_lifting_3
  rw [hdiff]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2)) +
        h * (4 / ‖ρ * (ρ + 1)‖) := by linarith
    _ = _ := by ring

end zeta_zero_counting_bounds
end invariant_function_structure
