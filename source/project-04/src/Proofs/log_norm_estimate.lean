import Proofs.holomorphic_nonvanishing_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace log_norm_continuity

theorem log_norm_close_if_close {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < squared_norm_sum_main_multivariable_approximation w) (h : 16 * squared_norm_sum_main_multivariable_approximation (v - w) ≤ squared_norm_sum_main_multivariable_approximation w) :
    |Real.log (squared_norm_sum_main_multivariable_approximation v) - Real.log (squared_norm_sum_main_multivariable_approximation w)| ≤ 1 := by
  have h1 : squared_norm_sum_main_multivariable_approximation v ≤ 2 * squared_norm_sum_main_multivariable_approximation w + 2 * squared_norm_sum_main_multivariable_approximation (v - w) := by simpa using variance_triangle_inequality w (v - w)
  have h2 : squared_norm_sum_main_multivariable_approximation w ≤ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * squared_norm_sum_main_multivariable_approximation (v - w) := by
    have e : squared_norm_sum_main_multivariable_approximation ((-1 : ℂ) • (v - w)) = squared_norm_sum_main_multivariable_approximation (v - w) := by simp only [norm_sq_smul_norm_sq_properties_and_scaling, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using variance_triangle_inequality v ((-1 : ℂ) • (v - w))
  have fatou_component : 0 < squared_norm_sum_main_multivariable_approximation v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw fatou_component (by linarith)], key fatou_component hw (by linarith)⟩

end log_norm_continuity

theorem main_result_placeholder_covering_map_analytic_foundations : four_hypotheses_implies_chart_weighted_bound := by
  rintro - sh distance_p1X_2L fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := lower_bound_via_positive_family fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := holomorphic_family_lipschitz_bound sh distance_p1X_2L hU hW
  obtain ⟨K, hK, h_val_equiv⟩ := normalized_eval_pow_dominated U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, h_valuation_comap⟩ := normalized_eval_pow_dominated U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have omega1_relation : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, level_dvd_m⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * ratio_def U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨h_sigma_4, h_sigma_result⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < ratio_def U.Δ ξ := (normalized_eval_pos_iff _ _).2 (h_sigma_result ▸ hU.2.1 _ h_sigma_4)
  have hrc : r ≤ c * ratio_def U.Δ ξ := by
    calc r ≤ d * (K * ratio_def U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (h_val_equiv ξ) hd.le)
      _ = d * K * ratio_def U.Δ ξ := by ring
      _ ≤ c * ratio_def U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * ratio_def U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * ratio_def U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ h_sigma_4).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ h_sigma_4).1
  refine log_norm_continuity.log_norm_close_if_close hpos ?_
  have ideal_restriction_norm_bound : ratio_def U.Δ ξ ^ a ≤ A * le_sq_bound W (σ ξ) := by simpa only [h_sigma_result] using ha _ h_sigma_4
  have iterated_deriv_eq : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le omega1_relation]
  calc 16 * squared_norm_sum_main_multivariable_approximation ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * ratio_def U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((quadratic_form_le_card_norm_sq _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * ratio_def U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * le_sq_bound W (σ ξ))) := by
        gcongr
        exact (h_valuation_comap ξ).trans (by gcongr)
    _ = d ^ 2 * M * le_sq_bound W (σ ξ) := by ring
    _ ≤ le_sq_bound W (σ ξ) := mul_le_of_le_one_left hpos.le iterated_deriv_eq

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
