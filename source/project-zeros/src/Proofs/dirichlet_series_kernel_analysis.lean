module

public import Proofs.dirichlet_series_error_kernel
public import Proofs.sieve_density_frobenius
import Proofs.finite_difference_kernel
import Proofs.mellin_transform_hat

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace dirichlet_series_kernel_analysis

theorem dirichlet_series_term_formula (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    dirichlet_series_prime_term sh σ s pj = (shapiro_weight_log_prime sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold dirichlet_series_prime_term shapiro_weight_log_prime
  split_ifs with hp
  · congr
  · simp

theorem complex_power_regrouping (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem dirichlet_term_norm_line_independence (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖dirichlet_series_prime_term sh σ (2 + t * I) pj‖ = ‖dirichlet_series_prime_term sh σ 2 pj‖ := by
  rw [dirichlet_series_term_formula, dirichlet_series_term_formula, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : shapiro_weight_log_prime sh σ pj = 0
    · simp [hc]
    · have kernel_nonzero_2 : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold shapiro_weight_log_prime; exact if_neg kernel_nonzero_2) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem dirichlet_term_summable_at_two (D : analytic_input_data sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖dirichlet_series_prime_term sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.power_series_sum_definition σ 2 (by norm_num)).summable

theorem dirichlet_term_measurable (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => dirichlet_series_prime_term sh σ (2 + t * I) pj := by
  simp only [dirichlet_series_term_formula]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem kernel_decay_bound_dirichlet_series_kernel_analysis {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖finite_difference_integral_kernel ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have hasFDeriv_re_of_hasDerivAt : (2 + t * I : ℂ).re = 2 := by simp
  have hle := kernel_norm_bound_spectral_character_approximation hξ hh (s := 2 + t * I) (by rw [hasFDeriv_re_of_hasDerivAt]; norm_num)
  rw [hasFDeriv_re_of_hasDerivAt] at hle
  have main_implication_one_holds_number_theoretic_transfer : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have corollary_Q : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have h_embedding_prop_2 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖finite_difference_integral_kernel ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos h_embedding_prop_2
    _ = _ := div_eq_mul_inv _ _

theorem kernel_continuous_dirichlet_series_kernel_analysis {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => finite_difference_integral_kernel ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := kernel_differentiable hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem kernel_integrable_dirichlet_series_kernel_analysis {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => finite_difference_integral_kernel ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (kernel_continuous_dirichlet_series_kernel_analysis hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => kernel_decay_bound_dirichlet_series_kernel_analysis hξ hh t)

theorem fourier_inversion_formula {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I) =
      ((shapiro_weight_log_prime sh σ pj * ramp_clamp_function ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I) =
        (shapiro_weight_log_prime sh σ pj : ℂ) *
          (finite_difference_integral_kernel ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [dirichlet_series_term_formula, complex_power_regrouping]
      ring
    have sc_inv_lam_pow_c := mellin_inversion_hat_function hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at sc_inv_lam_pow_c
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, sc_inv_lam_pow_c]
    push_cast
    ring
  · have h0 : shapiro_weight_log_prime sh σ pj = 0 := by unfold shapiro_weight_log_prime; exact if_neg hp
    have e : ∀ t : ℝ, dirichlet_series_prime_term sh σ (2 + t * I) pj = 0 := fun t => by rw [dirichlet_series_term_formula, h0]; simp
    simp [e, h0]

end dirichlet_series_kernel_analysis

theorem analytic_input_data.dirichlet_has_sum_via_integral (D : analytic_input_data sh) (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((shapiro_weight_log_prime sh σ pj * ramp_clamp_function ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (2 + t * I)) := by
  have hW := dirichlet_series_kernel_analysis.kernel_integrable_dirichlet_series_kernel_analysis hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I)‖ =
        ‖dirichlet_series_prime_term sh σ 2 pj‖ * ‖finite_difference_integral_kernel ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, dirichlet_series_kernel_analysis.dirichlet_term_norm_line_independence]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖dirichlet_series_prime_term sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (dirichlet_series_kernel_analysis.dirichlet_term_measurable σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I)‖) =
          fun pj => ‖dirichlet_series_prime_term sh σ 2 pj‖ * ∫ t : ℝ, ‖finite_difference_integral_kernel ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (dirichlet_series_kernel_analysis.dirichlet_term_summable_at_two D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have existence_special_eigenvector : ∀ t : ℝ, ∑' pj : ℕ × ℕ, dirichlet_series_prime_term sh σ (2 + t * I) pj * finite_difference_integral_kernel ξ h (2 + t * I) =
      D.dirichlet_series_error_term σ ξ h (2 + t * I) := by
    intro t
    have hs := D.power_series_sum_definition σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [analytic_input_data.dirichlet_series_error_term, logDeriv_apply]
  simp_rw [existence_special_eigenvector] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (dirichlet_series_kernel_analysis.fourier_inversion_formula hξ hh σ pj).symm

end spectral_character_approximation
