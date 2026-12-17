import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeros_summability_decay
import Proofs.zeta_integral_bounds

namespace invariant_function_structure
namespace Core
namespace residue_zeta_bounds

open Complex

theorem residue_sum_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f : ℂ → ℂ) (K : ℝ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    ‖sum_bound_bounded_arithmetic_instances_2 F f‖ ≤ sum_analytic_order_times_real_function F (fun ρ => ‖f ρ‖) := by
  have hsum := summable_zeros_weighted F hF hG s₀ h₀
  have hn : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * f ρ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hsum.mul_left (max K 0))
    rw [norm_mul, Complex.norm_natCast]
    have h1 := hf ρ ρ.2
    have hp : (0 : ℝ) ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by positivity
    have h2 : K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) ≤
        max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖f ρ‖
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = max K 0 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
          ring
  unfold sum_bound_bounded_arithmetic_instances_2 sum_analytic_order_times_real_function
  refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq ?_)
  congr 1
  ext ρ
  rw [norm_mul, Complex.norm_natCast]

theorem residue_sum_linearity (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f g : ℂ → ℂ) (K : ℝ) (r : ℂ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)))
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    (sum_bound_bounded_arithmetic_instances_2 F f - sum_bound_bounded_arithmetic_instances_2 F g) / r = sum_bound_bounded_arithmetic_instances_2 F (fun ρ => (f ρ - g ρ) / r) := by
  unfold sum_bound_bounded_arithmetic_instances_2
  have h1 := summable_zeros_with_decay F hF hG s₀ h₀ f K hf
  have h2 := summable_zeros_with_decay F hF hG s₀ h₀ g K hg
  rw [← h1.tsum_sub h2, ← tsum_div_const]
  congr 1
  ext ρ
  ring

theorem zeta_function_bound_residue_zeta_bounds (y : ℝ) (hy : 2 ≤ y) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖riemann_zeta_partial_integral y ρ‖ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hb := zeta_integral_critical_line_bound y hy ρ hρ
  have quadratic_form_real_part_nonnegativity : (1 / 2 : ℝ) ≤ ‖ρ‖ := by rw [← hρ]; exact Complex.re_le_norm ρ
  have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    rw [hρ]
    nlinarith
  have hm : ‖ρ‖ ≤ ‖ρ + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hA : 0 ≤ y ^ (3 / 2 : ℝ) + 4 * y := by
    have : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hpos : 0 < (1 + ‖ρ‖) ^ 2 / 9 := by positivity
  have hden : (1 + ‖ρ‖) ^ 2 / 9 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg ρ]
  have h1 : (y ^ (3 / 2 : ℝ) + 4 * y) / ‖ρ * (ρ + 1)‖ ≤
      (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) :=
    div_le_div_of_nonneg_left hA hpos hden
  have hbase : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith [norm_nonneg ρ]
  have h2 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = ((1 + ‖ρ‖) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
  have h4 : (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) =
      9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(2 : ℝ)) := by
    rw [h3]
    field_simp
  calc ‖riemann_zeta_partial_integral y ρ‖ ≤ _ := hb
    _ ≤ _ := h1
    _ = _ := h4
    _ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

end residue_zeta_bounds
end Core
end invariant_function_structure
