import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeros_summability_decay
import Proofs.digamma_gamma_log_bound
import Proofs.vonmangoldt_lseries_bound
import Proofs.dirichlet_integral_identity

namespace invariant_function_structure
namespace Core
namespace cauchy_kernel_integral_bounds

open Complex Filter Topology Metric

private lemma cauchy_kernel_lower_bound (u : ℝ) :
    1 / (1 + u ^ 2) ≤ 3 / 2 * (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2)) := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e, div_le_iff₀ (by positivity)]
  rw [show (3 : ℝ) / 2 * (3 / 2 / ((3 / 2) ^ 2 + u ^ 2)) * (1 + u ^ 2)
      = (9 / 4) * (1 + u ^ 2) / ((3 / 2) ^ 2 + u ^ 2) by ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma cauchy_kernel_upper_bound (u : ℝ) :
    ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2) ≤ 3 / 2 * (1 / (1 + u ^ 2)) := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e, div_le_iff₀ (by positivity)]
  rw [show (3 : ℝ) / 2 * (1 / (1 + u ^ 2)) * ((3 / 2) ^ 2 + u ^ 2)
      = (3 / 2) * ((3 / 2) ^ 2 + u ^ 2) / (1 + u ^ 2) by ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma shifted_cauchy_kernel_nonneg (u : ℝ) :
    0 ≤ ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + u ^ 2) := by
  have e : ((2 : ℝ) - 1 / 2) = 3 / 2 := by norm_num
  rw [e]; positivity

private lemma integral_cauchy_kernel_inequality (F : ℂ → ℂ) (t : ℝ) :
    sum_analytic_order_times_real_function F (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      3 / 2 * sum_analytic_order_times_real_function F (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) := by
  unfold sum_analytic_order_times_real_function
  by_cases hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2)))
  · have pfaffian_as_determinant_of_submatrix : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
        (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) := by
      refine (hs.mul_left (3 / 2)).of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      · exact mul_nonneg (Nat.cast_nonneg _) (shifted_cauchy_kernel_nonneg _)
      · have h := cauchy_kernel_upper_bound ((ρ : ℂ).im - t)
        have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
        calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
              (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))
            ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (3 / 2 * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))) :=
              mul_le_mul_of_nonneg_left h hn
          _ = 3 / 2 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))) := by
              ring
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun ρ => ?_) hs (pfaffian_as_determinant_of_submatrix.mul_left _)
    have h := cauchy_kernel_lower_bound ((ρ : ℂ).im - t)
    have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + ((ρ : ℂ).im - t) ^ 2))
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (3 / 2 * (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) :=
          mul_le_mul_of_nonneg_left h hn
      _ = 3 / 2 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2))) := by ring
  · rw [tsum_eq_zero_of_not_summable hs]
    refine mul_nonneg (by norm_num) (tsum_nonneg fun ρ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (shifted_cauchy_kernel_nonneg _)

private lemma core_real_part_bound (c : ℕ → ℂ) (m a b : ℕ) (Q t : ℝ) (hQ : 1 ≤ Q)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) :
    3 / 2 * (core_log_gamma_expression m a b Q (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
        LSeries c (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re ≤
      Real.log Q + 3 * ((a + b + m : ℕ) : ℝ) * (1 + Real.log (|t| + 2)) := by
  set s : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I with h_s_def
  have hsre : s.re = 2 := by simp [s]
  have im_eq_neg_c_sq : s.im = t := by simp [s]
  have h1 : (1 / s).re ≤ 1 / 2 := by
    have hn : Complex.normSq s = 4 + t ^ 2 := by
      rw [Complex.normSq_apply, hsre, im_eq_neg_c_sq]; ring
    rw [one_div, Complex.inv_re, hn, hsre, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have h2 : (1 / (s - 1)).re ≤ 1 := by
    have hasFDeriv_re_of_hasDerivAt : (s - 1).re = 1 := by simp [s]; norm_num
    have hasFDeriv_im_of_hasDerivAt : (s - 1).im = t := by simp [s]
    have hn : Complex.normSq (s - 1) = 1 + t ^ 2 := by
      rw [Complex.normSq_apply, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt]; ring
    rw [one_div, Complex.inv_re, hn, hasFDeriv_re_of_hasDerivAt, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have hg1 : (logDeriv Gammaℝ s).re ≤ Real.log (|t| + 2) / 2 :=
    log_derivative_gamma_real_bound 2 t le_rfl (by norm_num)
  have hg2 : (logDeriv Gammaℝ (s + 1)).re ≤ Real.log (|t| + 2) / 2 := by
    have e : s + 1 = ((3 : ℝ) : ℂ) + (t : ℂ) * I := by
      rw [h_s_def]; push_cast; ring
    rw [e]
    exact log_derivative_gamma_real_bound 3 t (by norm_num) le_rfl
  have hL : ‖LSeries c s‖ ≤ 1.1 * ((a + b : ℕ) : ℝ) :=
    lseries_norm_bound_vonmangoldt c _ hc s (by rw [hsre])
  have h_neg_re_le_norm : -(LSeries c s).re ≤ ‖LSeries c s‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hG : (core_log_gamma_expression m a b Q s).re =
      (m : ℝ) * ((1 / s).re + (1 / (s - 1)).re) + Real.log Q / 2 +
        (a : ℝ) * (logDeriv Gammaℝ s).re + (b : ℝ) * (logDeriv Gammaℝ (s + 1)).re := by
    simp only [core_log_gamma_expression, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.div_ofNat_re, Complex.ofReal_re]
  have h_log_eq : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have w_log_t : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm' : (m : ℝ) * ((1 / s).re + (1 / (s - 1)).re) ≤ (m : ℝ) * (3 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have ha' : (a : ℝ) * (logDeriv Gammaℝ s).re ≤ (a : ℝ) * (Real.log (|t| + 2) / 2) :=
    mul_le_mul_of_nonneg_left hg1 ha
  have hb' : (b : ℝ) * (logDeriv Gammaℝ (s + 1)).re ≤ (b : ℝ) * (Real.log (|t| + 2) / 2) :=
    mul_le_mul_of_nonneg_left hg2 hb
  rw [Complex.sub_re, hG]
  push_cast at hL ⊢
  nlinarith [mul_nonneg hm w_log_t, mul_nonneg ha w_log_t, mul_nonneg hb w_log_t]

theorem log_deriv_upper_bound {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  have fiber_product_construction := sum_log_deriv_equals_lseries_real_part S F c m a b Q hF hsym 2 t one_lt_two
  calc ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2))
      ≤ ∑ j ∈ S, 3 / 2 * sum_analytic_order_times_real_function (F j)
          (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) :=
        Finset.sum_le_sum fun j _ => integral_cauchy_kernel_inequality (F j) t
    _ = 3 / 2 * ∑ j ∈ S, sum_analytic_order_times_real_function (F j)
          (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) := by
        rw [Finset.mul_sum]
    _ = 3 / 2 * ∑ j ∈ S, (core_log_gamma_expression (m j) (a j) (b j) (Q j) (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
          LSeries (c j) (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
        rw [fiber_product_construction]
    _ = ∑ j ∈ S, 3 / 2 * (core_log_gamma_expression (m j) (a j) (b j) (Q j) (((2 : ℝ) : ℂ) + (t : ℂ) * I) -
          LSeries (c j) (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
        core_real_part_bound (c j) (m j) (a j) (b j) (Q j) t (hF j hj).2.2.2.1 (hF j hj).2.2.2.2.1

end cauchy_kernel_integral_bounds
end Core
end invariant_function_structure
