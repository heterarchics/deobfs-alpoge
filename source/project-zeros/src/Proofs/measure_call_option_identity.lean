module

public import Proofs.convex_integral_squeeze

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace call_option_measure_moments

theorem call_option_price_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ] (int : Integrable (fun a => a) μ)
    (b : ℝ) :
    Tendsto (fun ξ : ℝ => ξ * (∫ a, max (a - (b - ξ⁻¹)) 0 ∂μ - ∫ a, max (a - b) 0 ∂μ)) atTop
      (𝓝 (μ.real (Ici b))) := by
  rw [← integral_indicator_one measurableSet_Ici]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (F := fun ξ a => ξ * (max (a - (b - ξ⁻¹)) 0 - max (a - b) 0)) (.of_forall fun ξ => by fun_prop)
    ?_ (integrable_const 1) ?_).congr fun ξ => ?_
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    refine .of_forall fun a => ?_
    simpa [abs_mul, abs_of_pos hξ, hξ.ne'] using
      mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs (a - (b - ξ⁻¹)) (a - b) 0) hξ.le
  · refine .of_forall fun a => tendsto_const_nhds.congr' ?_
    rcases le_or_gt b a with ha | ha
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      rw [max_eq_left (by linarith [inv_pos.2 hξ]), max_eq_left (by linarith)]
      simp [ha, hξ.ne']
    · filter_upwards [eventually_gt_atTop (b - a)⁻¹] with ξ hξ
      have := inv_lt_of_inv_lt₀ (sub_pos.2 ha) hξ
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp [ha]
  · rw [integral_const_mul, integral_sub (integrable_sign_function int _) (integrable_sign_function int _)]

theorem measure_determined_by_call_prices {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun a => a) μ) (hν : Integrable (fun a => a) ν)
    (h : ∀ r, ∫ a, max (a - r) 0 ∂μ = ∫ a, max (a - r) 0 ∂ν) : μ = ν := by
  refine Measure.ext_of_Ici μ ν fun b => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).1 (tendsto_nhds_unique (call_option_price_tendsto hμ b) ?_)
  simpa only [← h, measureReal_def] using call_option_price_tendsto hν b

end call_option_measure_moments
end entropy_decomposition_determinant
