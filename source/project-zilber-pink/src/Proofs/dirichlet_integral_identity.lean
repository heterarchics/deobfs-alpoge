import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeros_summability_decay
import Proofs.resolvent_log_derivative_bound
import Proofs.log_deriv_critical_line
import Proofs.entire_function_growth
import Proofs.analytic_order_product
import Proofs.vonmangoldt_lseries_bound

namespace invariant_function_structure
namespace Core
namespace cauchy_kernel_integral_bounds

open Complex Filter Topology Metric

theorem sum_log_deriv_equals_lseries_real_part {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (core_log_gamma_expression (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  classical
  set P : ℂ → ℂ := fun z => ∏ j ∈ S, F j z with h_p_def_2
  have hd : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => (hF j hj).1
  have hG : ∀ j ∈ S, growth_bound_exp_one_half_power (F j) := fun j hj => (hF j hj).2.1
  have hz : ∀ j ∈ S, ∀ w : ℂ, F j w = 0 → w.re = 1 / 2 := fun j hj => (hF j hj).2.2.1
  have nonvanishing_log_representation : ∀ j ∈ S, ∀ w : ℂ, 1 < w.re →
      logDeriv (F j) w = core_log_gamma_expression (m j) (a j) (b j) (Q j) w - LSeries (c j) w :=
    fun j hj => (hF j hj).2.2.2.2.2
  have h_divides_2 : Differentiable ℂ P := by
    intro w
    exact DifferentiableAt.fun_finsetProd (fun j hj => hd j hj w)
  have hPG : growth_bound_exp_one_half_power P := finite_product_preserves_growth S F hG
  have hPz : ∀ w : ℂ, P w = 0 → w.re = 1 / 2 := by
    intro w hw
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp hw
    exact hz j hj w h
  have kernel_nonzero : ∀ w : ℂ, w.re ≠ 1 / 2 → P w ≠ 0 := fun w hw h => hw (hPz w h)
  obtain ⟨κ, hκ⟩ := log_deriv_real_part_formula P h_divides_2 hPG hPz
  have hP2 : P 2 ≠ 0 := kernel_nonzero 2 (by norm_num)
  have h_factorization_13 : {τ : ℝ | P ((1 / 2 : ℂ) + (τ : ℂ) * I) = 0}.Countable := by
    have hinj : Function.Injective (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * I) := by
      intro x y hxy
      have := congrArg Complex.im hxy
      simpa using this
    exact (zero_factorization_log_deriv.zeros_of_nonvanishing_holomorphic_are_countable P h_divides_2 2 hP2).preimage hinj
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, P ((1 / 2 : ℂ) + (t₁ : ℂ) * I) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply Cardinal.not_countable_real
    refine h_factorization_13.mono ?_
    intro τ _
    exact hcon τ
  have h_nonneg_expression : κ = 0 := by
    have h1 := hκ _ ht₁
    rw [log_derivative_real_part_vanishes_on_critical_line P h_divides_2 hsym t₁ ht₁] at h1
    have h2 : sum_analytic_order_times_real_function P (fun ρ => (((1 / 2 : ℂ) + (t₁ : ℂ) * I).re - 1 / 2) /
        ‖((1 / 2 : ℂ) + (t₁ : ℂ) * I) - ρ‖ ^ 2) = 0 := by
      unfold sum_analytic_order_times_real_function
      simp
    linarith
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with z_def
  have beta_re_le_z_re : z.re = σ := by simp [z_def]
  have h_normalized_ratio : ∀ j ∈ S, F j z ≠ 0 := fun j hj h => by
    have := hz j hj z h
    rw [beta_re_le_z_re] at this
    linarith
  have h_p_z_ne_zero : P z ≠ 0 := kernel_nonzero z (by rw [beta_re_le_z_re]; linarith)
  have log_bound_2 := hκ z h_p_z_ne_zero
  rw [h_nonneg_expression, zero_add] at log_bound_2
  have log_witness_bound : logDeriv P z = ∑ j ∈ S, logDeriv (F j) z :=
    logDeriv_fun_prod h_normalized_ratio (fun j hj => hd j hj z)
  have jacobian_eq : ∀ j ∈ S,
      sum_analytic_order_times_real_function (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
        sum_analytic_order_times_real_function (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) := by
    intro j hj
    unfold sum_analytic_order_times_real_function
    refine tsum_congr (fun ρ => ?_)
    have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
    have hn : ‖z - (ρ : ℂ)‖ ^ 2 = (σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, beta_re_le_z_re, hρ]
      have h_im_lower_bound_3 : z.im = t := by simp [z_def]
      rw [h_im_lower_bound_3]
      ring
    show _ * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2)) =
      _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
    rw [hn, beta_re_le_z_re]
  have hsum : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) ρ) := by
    intro j hj
    have hδ : 0 < σ - 1 / 2 := by linarith
    set A : ℝ := (1 + ‖z‖) / (σ - 1 / 2) + 1 with hA
    have h_poly_coeff_nonneg : 0 < A := by positivity
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      ((summable_zeros_weighted (F j) (hd j hj) (hG j hj) z (h_normalized_ratio j hj)).mul_left ((σ - 1 / 2) * A ^ 2))
    · show 0 ≤ _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
      rw [beta_re_le_z_re]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le (by positivity))
    · have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
      have sigma_minus_half_le_norm : σ - 1 / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (z - (ρ : ℂ))
        rw [Complex.sub_re, beta_re_le_z_re, hρ, abs_of_pos hδ] at h1
        exact h1
      have rho_pow_pos : ‖(ρ : ℂ)‖ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := by
        have : (ρ : ℂ) = z - (z - (ρ : ℂ)) := by ring
        calc ‖(ρ : ℂ)‖ = ‖z - (z - (ρ : ℂ))‖ := by rw [← this]
          _ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := norm_sub_le _ _
      have hnz : 0 ≤ ‖(ρ : ℂ)‖ := norm_nonneg _
      have hx1 : 1 ≤ 1 + ‖(ρ : ℂ)‖ := by linarith
      have hx0 : 0 < 1 + ‖(ρ : ℂ)‖ := by linarith
      have h_dist_lower_bound : 1 + ‖(ρ : ℂ)‖ ≤ A * ‖z - (ρ : ℂ)‖ := by
        have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) / (σ - 1 / 2) * ‖z - (ρ : ℂ)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left sigma_minus_half_le_norm (by positivity)
        rw [hA, add_mul, one_mul]
        linarith
      have hrp : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
        rwa [Real.rpow_neg hx0.le, Real.rpow_two] at this
      have hD0 : 0 < ‖z - (ρ : ℂ)‖ := lt_of_lt_of_le hδ sigma_minus_half_le_norm
      have hg : (z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2 ≤
          (σ - 1 / 2) * A ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
        rw [beta_re_le_z_re, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (1 + ‖(ρ : ℂ)‖) ^ 2 ≤ (A * ‖z - (ρ : ℂ)‖) ^ 2 := pow_le_pow_left₀ hx0.le h_dist_lower_bound 2
        have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
        have h4 : (σ - 1 / 2) * (A * ‖z - (ρ : ℂ)‖) ^ 2 =
            (σ - 1 / 2) * A ^ 2 * ‖z - (ρ : ℂ)‖ ^ 2 := by ring
        linarith
      have hN : (0 : ℝ) ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
      have hK0 : 0 ≤ (σ - 1 / 2) * A ^ 2 := by positivity
      show (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2) ≤
        (σ - 1 / 2) * A ^ 2 *
          ((analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)))
      calc _ ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) *
            ((σ - 1 / 2) * A ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hrp hK0)) hN
        _ = _ := by ring
  calc ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2))
      = ∑ j ∈ S, sum_analytic_order_times_real_function (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        Finset.sum_congr rfl jacobian_eq
    _ = sum_analytic_order_times_real_function P (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        by
          have H_product_rule := integral_analytic_order_product_sum S F hd z h_normalized_ratio (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) hsum
          rw [← h_p_def_2] at H_product_rule
          exact H_product_rule.symm
    _ = (logDeriv P z).re := log_bound_2.symm
    _ = (∑ j ∈ S, logDeriv (F j) z).re := by rw [log_witness_bound]
    _ = ∑ j ∈ S, (logDeriv (F j) z).re := Complex.re_sum _ _
    _ = ∑ j ∈ S, (core_log_gamma_expression (m j) (a j) (b j) (Q j) z - LSeries (c j) z).re :=
        Finset.sum_congr rfl (fun j hj => by rw [nonvanishing_log_representation j hj z (by rw [beta_re_le_z_re]; exact hσ)])

end cauchy_kernel_integral_bounds
end Core
end invariant_function_structure
