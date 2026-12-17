import Proofs.liouville_chart_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace maximum_principle_auxiliary

theorem maximum_principle_complex_half_plane {v : ℂ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn v {s | 1 ≤ ‖s‖})
    (hlim : Tendsto v (Bornology.cobounded ℂ) (𝓝 0))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ s, 1 < ‖s‖ → 0 < v s → IsLocalMax v s → ∀ᶠ z in 𝓝 s, v z = v s)
    (h_deriv_bound_8 : ∀ s, ‖s‖ = 1 → v s ≤ b) {s : ℂ} (hs : 1 ≤ ‖s‖) : v s ≤ b := by
  by_contra hlt
  have hbs : b < v s := not_le.mp hlt
  have hpos : 0 < v s := hb.trans_lt hbs
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v s)) := by
    refine Metric.isCompact_of_isClosed_isBounded (hc.preimage_isClosed_of_isClosed nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat isClosed_Ici) ?_
    refine Bornology.IsBounded.subset ?_ inter_subset_right
    rw [Bornology.isBounded_def]
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with z hz
    exact not_le.mpr hz
  obtain ⟨y, hy, h_max_on⟩ := hK.exists_isMaxOn ⟨s, hs, le_refl (v s)⟩ (hc.mono inter_subset_left)
  have cubic_diophantine_bound_for_helper_fn : ∀ z : ℂ, 1 ≤ ‖z‖ → v z ≤ v y := fun z hz => by
    by_cases h : v s ≤ v z
    · exact h_max_on ⟨hz, h⟩
    · exact (not_le.mp h).le.trans hy.2
  have hK' : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v y)) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat isClosed_Ici)
      fun z hz => ⟨hz.1, le_trans (b := v y) hy.2 hz.2⟩
  obtain ⟨w, hw, h_wt_bound⟩ := hK'.exists_isMaxOn ⟨y, hy.1, le_refl (v y)⟩ continuous_norm.continuousOn
  have theta_series_eq : v s ≤ v w := le_trans hy.2 hw.2
  have hw1 : 1 < ‖w‖ := lt_of_le_of_ne hw.1 fun h => absurd (h_deriv_bound_8 w h.symm) (not_le.mpr (hbs.trans_le theta_series_eq))
  have box_extension_bound : ∀ᶠ z in 𝓝 w, 1 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw1
  have hloc : IsLocalMax v w := box_extension_bound.mono fun z hz => (cubic_diophantine_bound_for_helper_fn z hz.le).trans hw.2
  have hnorm : IsLocalMax (fun z : ℂ => ‖z‖) w := by
    filter_upwards [box_extension_bound, homogeneous_lift_valuation_coefficient_matrix_encoding w hw1 (hpos.trans_le theta_series_eq) hloc] with z hz hz'
    exact h_wt_bound ⟨hz.le, show v y ≤ v z from hz' ▸ hw.2⟩
  have h_smul_in_poly : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 1) (𝓝 w) := by
    have : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, height_eq_one_when_in_ring⟩ := ((h_smul_in_poly.eventually hnorm).and self_mem_nhdsWithin).exists
  beta_reduce at ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at ht
  nlinarith

theorem power_inequality_implies_base_inequality {u b K : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, u ^ k ≤ K * b ^ k) : u ≤ b := by
  by_contra hlt
  have hbu : b < u := not_le.mp hlt
  rcases hb.eq_or_lt with rfl | hb'
  · have := h 1
    simp at this
    linarith
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K ((one_lt_div hb').mpr hbu)
    rw [div_pow, lt_div_iff₀ (pow_pos hb' k)] at hk
    exact absurd (h k) (not_le.mpr hk)

end maximum_principle_auxiliary

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
