import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.lfunc_log_derivative
import Proofs.dirichlet_series_mangoldt
import Proofs.digamma_log_gamma_bounds
import Proofs.von_mangoldt_lseries_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma core_real_part_bound (m a b : ℕ) (Q : ℝ) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n)
    (α : ℝ) (hα : 1 / 2 < α) :
    (Core.core_log_gamma_expression m a b Q ((1 / 2 + α : ℝ) : ℂ) - LSeries c ((1 / 2 + α : ℝ) : ℂ)).re ≤
      Real.log Q / 2 + (m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        ((a + b : ℕ) : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + dirichlet_series_von_mangoldt (1 / 2 + α)) := by
  have hσ1 : 1 < 1 / 2 + α := by linarith
  have h_sigma_exists_2 : 0 < 1 / 2 + α := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : ((m : ℂ) * (1 / ((1 / 2 + α : ℝ) : ℂ) + 1 / (((1 / 2 + α : ℝ) : ℂ) - 1))).re =
      (m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) := by
    have e : (m : ℂ) * (1 / ((1 / 2 + α : ℝ) : ℂ) + 1 / (((1 / 2 + α : ℝ) : ℂ) - 1)) =
        (((m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [e, Complex.ofReal_re]
  have h2 : ((Real.log Q : ℂ) / 2).re = Real.log Q / 2 := by
    have e : (Real.log Q : ℂ) / 2 = ((Real.log Q / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
  have nonvanishing_log_representation : Real.log ((1 / 2 + α) / (2 * Real.pi)) ≤ Real.log ((α + 3 / 2) / (2 * Real.pi)) :=
    Real.log_le_log (div_pos h_sigma_exists_2 hpi) (div_le_div_of_nonneg_right (by linarith) hpi.le)
  have h3 : ((a : ℂ) * logDeriv Gammaℝ ((1 / 2 + α : ℝ) : ℂ)).re ≤
      (a : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := log_deriv_gamma_bound (1 / 2 + α) h_sigma_exists_2
    linarith
  have h4 : ((b : ℂ) * logDeriv Gammaℝ (((1 / 2 + α : ℝ) : ℂ) + 1)).re ≤
      (b : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have e : ((1 / 2 + α : ℝ) : ℂ) + 1 = ((α + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact log_deriv_gamma_bound (α + 3 / 2) (by linarith)
  have h5 : -(LSeries c ((1 / 2 + α : ℝ) : ℂ)).re ≤ ((a + b : ℕ) : ℝ) * dirichlet_series_von_mangoldt (1 / 2 + α) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (lseries_norm_bound_von_mangoldt c _ hc _ hσ1))
  unfold Core.core_log_gamma_expression
  rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re, h1, h2]
  simp only [Nat.cast_add] at h5 ⊢
  linarith [h3, h4, h5]

theorem sum_core_bound {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (α : ℝ) (hα : 1 / 2 < α) :
    ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 +
        (∑ j ∈ S, (m j : ℝ)) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + dirichlet_series_von_mangoldt (1 / 2 + α)) := by
  have key := Core.sum_log_deriv_equals_lseries_real_part S F c m a b Q hF hsym (1 / 2 + α) 0 (by linarith)
  have e1 : ∀ j, Core.sum_analytic_order_times_real_function (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) =
      Core.sum_analytic_order_times_real_function (F j) (fun ρ => ((1 / 2 + α) - 1 / 2) / (((1 / 2 + α) - 1 / 2) ^ 2 +
        (ρ.im - 0) ^ 2)) := by
    intro j
    congr 1
    funext ρ
    rw [add_sub_cancel_left, sub_zero]
  have e2 : ((1 / 2 + α : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((1 / 2 + α : ℝ) : ℂ) := by simp
  rw [Finset.sum_congr rfl (fun j _ => e1 j), key, e2]
  calc _ ≤ ∑ j ∈ S, (Real.log (Q j) / 2 + (m j : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        ((a j + b j : ℕ) : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 +
          dirichlet_series_von_mangoldt (1 / 2 + α))) :=
        Finset.sum_le_sum (fun j hj => core_real_part_bound (m j) (a j) (b j) (Q j) (c j)
          (hF j hj).2.2.2.2.1 α hα)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul,
        Finset.sum_mul]

end zeta_zero_counting_bounds
end invariant_function_structure
