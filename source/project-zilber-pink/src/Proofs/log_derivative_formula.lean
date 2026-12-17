import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.analytic_order_zeros
import Proofs.zero_counting_bound
import Proofs.polynomial_growth_summable
import Proofs.log_derivative_zero_sum

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

private lemma homogeneous_poly_delta (F : ℂ → ℂ) (hF : Continuous F) (a : ℂ) (ha : F a ≠ 0) :
    ∃ ε > 0, ∀ ρ : ℂ, F ρ = 0 → ε ≤ ‖a - ρ‖ := by
  have hU : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  by_contra h
  have h' := not_le.mp h
  have hm : ρ ∈ ball a ε := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact h'
  exact hball hm hρ

private lemma analytic_order_summability (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F)
    (s₀ : ℂ) (hs₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := zero_counting_bound_zero_factorization_log_deriv_2 F hF hG s₀ hs₀
  refine summable_from_polynomial_growth_bound (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map (Function.Embedding.subtype _)) (by
    intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hρ
    exact ⟨x.2, hT x hx⟩)
  rwa [Finset.sum_map] at h

private lemma resolvent_difference_bound_zero_factorization_log_deriv (w ρ s₀ : ℂ) (δ δ₀ M : ℝ) (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hw : ‖w‖ ≤ M) (h1 : δ ≤ ‖w - ρ‖) (h2 : δ₀ ≤ ‖s₀ - ρ‖) :
    ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖ ≤
      (M + ‖s₀‖) * ((1 + M) / δ + 1) * ((1 + ‖s₀‖) / δ₀ + 1) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have ha : 0 < ‖w - ρ‖ := hδ.trans_le h1
  have hb : 0 < ‖s₀ - ρ‖ := hδ₀.trans_le h2
  have hne1 : w - ρ ≠ 0 := norm_pos_iff.mp ha
  have hne2 : s₀ - ρ ≠ 0 := norm_pos_iff.mp hb
  have heq : 1 / (w - ρ) - 1 / (s₀ - ρ) = (s₀ - w) / ((w - ρ) * (s₀ - ρ)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have h_delta_bound_3 := norm_nonneg ρ
  have hs0 := norm_nonneg s₀
  have rho_cont_diff : ‖ρ‖ ≤ ‖w‖ + ‖w - ρ‖ := by
    have h := norm_sub_le w (w - ρ); rwa [sub_sub_cancel] at h
  have h_pow_bound_5 : ‖ρ‖ ≤ ‖s₀‖ + ‖s₀ - ρ‖ := by
    have h := norm_sub_le s₀ (s₀ - ρ); rwa [sub_sub_cancel] at h
  obtain ⟨A, normalized_cross_term⟩ : ∃ A : ℝ, A = (1 + M) / δ + 1 := ⟨_, rfl⟩
  obtain ⟨B, h_l1_norm_height⟩ : ∃ B : ℝ, B = (1 + ‖s₀‖) / δ₀ + 1 := ⟨_, rfl⟩
  rw [← normalized_cross_term, ← h_l1_norm_height]
  have h_poly_coeff_nonneg : 0 < A := by rw [normalized_cross_term]; positivity
  have hB0 : 0 < B := by rw [h_l1_norm_height]; positivity
  have hA : 1 + ‖ρ‖ ≤ A * ‖w - ρ‖ := by
    have h : 1 + M ≤ (1 + M) / δ * ‖w - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
    have he : A * ‖w - ρ‖ = (1 + M) / δ * ‖w - ρ‖ + ‖w - ρ‖ := by rw [normalized_cross_term]; ring
    linarith
  have hB : 1 + ‖ρ‖ ≤ B * ‖s₀ - ρ‖ := by
    have h : 1 + ‖s₀‖ ≤ (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]; nlinarith
    have he : B * ‖s₀ - ρ‖ = (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ + ‖s₀ - ρ‖ := by rw [h_l1_norm_height]; ring
    linarith
  have theta_series_eq : ‖s₀ - w‖ ≤ M + ‖s₀‖ := by have h := norm_sub_le s₀ w; linarith
  have hr1 : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith
  have norm_inv_two_real_le_one : (1 + ‖ρ‖) ^ 2 ≤ A * B * (‖w - ρ‖ * ‖s₀ - ρ‖) := by
    have h := mul_le_mul hA hB (by linarith) (by positivity)
    nlinarith
  have house_pow_le_pow_house : ((1 + ‖ρ‖) ^ 2)⁻¹ ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hr1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
    rwa [Real.rpow_neg (by linarith), Real.rpow_two] at h
  calc ‖s₀ - w‖ / (‖w - ρ‖ * ‖s₀ - ρ‖) ≤ (M + ‖s₀‖) / (‖w - ρ‖ * ‖s₀ - ρ‖) := by gcongr
    _ ≤ (M + ‖s₀‖) * (A * B * ((1 + ‖ρ‖) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        nlinarith
    _ = ((M + ‖s₀‖) * A * B) * ((1 + ‖ρ‖) ^ 2)⁻¹ := by ring
    _ ≤ ((M + ‖s₀‖) * A * B) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left house_pow_le_pow_house (by positivity)

private lemma resolvent_derivative (n ρ c w : ℂ) (hw : w - ρ ≠ 0) :
    HasDerivAt (fun v : ℂ => n * (1 / (v - ρ) - c)) (-(n / (w - ρ) ^ 2)) w := by
  have h1 : HasDerivAt (fun v : ℂ => (v - ρ)⁻¹) (-1 / (w - ρ) ^ 2) w :=
    ((hasDerivAt_id' w).sub_const ρ).inv hw
  have h2 := (h1.sub_const c).const_mul n
  convert h2 using 1
  · funext v; simp only [one_div]
  · ring

private lemma local_resolvent_dominated_convergence (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s₀ : ℂ)
    (hs₀ : F s₀ ≠ 0) (z₁ : ℂ) (hz₁ : F z₁ ≠ 0) :
    ∃ δ > 0, (∀ w ∈ ball z₁ δ, ∀ ρ : ℂ, F ρ = 0 → δ ≤ ‖w - ρ‖) ∧
      ∃ u : {ρ : ℂ // F ρ = 0} → ℝ, Summable u ∧
        ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ →
          ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))‖ ≤ u ρ := by
  obtain ⟨ε, hε, hsep⟩ := homogeneous_poly_delta F hF.continuous z₁ hz₁
  obtain ⟨ε₀, hε₀, sep_instance⟩ := homogeneous_poly_delta F hF.continuous s₀ hs₀
  have hdist : ∀ w ∈ ball z₁ (ε / 2), ∀ ρ : ℂ, F ρ = 0 → ε / 2 ≤ ‖w - ρ‖ := by
    intro w hw ρ hρ
    have h1 := hsep ρ hρ
    have h2 : ‖z₁ - w‖ < ε / 2 := by
      rw [mem_ball, dist_eq_norm] at hw; rwa [norm_sub_rev]
    have h3 : ‖z₁ - ρ‖ ≤ ‖z₁ - w‖ + ‖w - ρ‖ := norm_sub_le_norm_sub_add_norm_sub z₁ w ρ
    linarith
  refine ⟨ε / 2, by positivity, hdist, ?_⟩
  obtain ⟨M, h_det_eq_4⟩ : ∃ M : ℝ, M = ‖z₁‖ + ε / 2 := ⟨_, rfl⟩
  obtain ⟨C, h_finrank_bound_5⟩ : ∃ C : ℝ,
      C = (M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) * ((1 + ‖s₀‖) / ε₀ + 1) := ⟨_, rfl⟩
  refine ⟨fun ρ => C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))),
    (analytic_order_summability F hF hG s₀ hs₀).mul_left C, ?_⟩
  intro ρ w hw
  have h_bound_result_3 : ‖w‖ ≤ M := by
    have h1 := norm_sub_norm_le w z₁
    have h2 : ‖w - z₁‖ < ε / 2 := by rw [mem_ball, dist_eq_norm] at hw; exact hw
    rw [h_det_eq_4]; linarith
  have hb := resolvent_difference_bound_zero_factorization_log_deriv w ρ s₀ (ε / 2) ε₀ M (by positivity) hε₀ h_bound_result_3
    (hdist w hw ρ ρ.2) (sep_instance ρ ρ.2)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) *
          ((1 + ‖s₀‖) / ε₀ + 1) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
        rw [h_finrank_bound_5]; ring

theorem log_derivative_integral_formula (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = sum_bound_bounded_arithmetic_instances_2 F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  have hUo : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  have hUc : IsPreconnected {z : ℂ | F z ≠ 0} := by
    have h := (zeros_of_nonvanishing_holomorphic_are_countable F hF s hs).isPathConnected_compl_of_one_lt_rank (by simp)
    have he : {ρ : ℂ | F ρ = 0}ᶜ = {z : ℂ | F z ≠ 0} := by ext z; simp
    rw [he] at h
    exact h.isConnected.isPreconnected
  have key : ∀ z₁ ∈ {z : ℂ | F z ≠ 0},
      DifferentiableAt ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ ∧
      deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ = 0 := by
    intro z₁ hz₁
    obtain ⟨δ, hδ, hdist, u, hu, hle⟩ := local_resolvent_dominated_convergence F hF hG s₀ hs₀ z₁ hz₁
    have kernel_nonzero : ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ → w - (ρ : ℂ) ≠ 0 := by
      intro ρ w hw h
      have h1 := hdist w hw ρ ρ.2
      rw [h, norm_zero] at h1
      linarith
    have hdiff : ∀ ρ : {ρ : ℂ // F ρ = 0}, DifferentiableOn ℂ
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))
        (ball z₁ δ) := fun ρ w hw =>
      (resolvent_derivative _ _ _ w (kernel_nonzero ρ w hw)).differentiableAt.differentiableWithinAt
    have hz : z₁ ∈ ball z₁ δ := mem_ball_self hδ
    have hT := differentiableOn_tsum_of_summable_norm hu hdiff isOpen_ball hle
    have h_poly_ideal := hasSum_deriv_of_summable_norm hu hdiff isOpen_ball hle hz
    have last_component_6 := hT.differentiableAt (isOpen_ball.mem_nhds hz)
    have h_analytic_on_ball_2 : DifferentiableAt ℂ (logDeriv F) z₁ := by
      have hA := (hF.analyticAt z₁).deriv
      exact hA.differentiableAt.div (hF z₁) hz₁
    refine ⟨h_analytic_on_ball_2.sub last_component_6, ?_⟩
    rw [deriv_fun_sub h_analytic_on_ball_2 last_component_6]
    have h1 : (fun ρ : {ρ : ℂ // F ρ = 0} => deriv
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁) =
        fun ρ : {ρ : ℂ // F ρ = 0} =>
          -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (z₁ - ρ) ^ 2) := by
      funext ρ
      exact (resolvent_derivative _ _ _ z₁ (kernel_nonzero ρ z₁ hz)).deriv
    rw [h1] at h_poly_ideal
    rw [h_poly_ideal.unique (log_deriv_has_sum F hF hG z₁ hz₁), sub_self]
  have le_mul_of_one : DifferentiableOn ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).1.differentiableWithinAt
  have homogeneous_poly_deriv_at_zero : Set.EqOn (deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))) 0
      {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).2
  have hΦ := hUo.is_const_of_deriv_eq_zero hUc le_mul_of_one homogeneous_poly_deriv_at_zero hs hs₀
  simp only [sub_self, mul_zero, tsum_zero, sub_zero] at hΦ
  simp only [sum_bound_bounded_arithmetic_instances_2]
  linear_combination hΦ

end zero_factorization_log_deriv
end Core
end invariant_function_structure
