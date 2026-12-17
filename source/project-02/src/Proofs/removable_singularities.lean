import Mathlib

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.removable_singularities_2

private theorem punctured_ball_is_preconnected_removable_singularities_2 (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have himage : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext s
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff, mem_image, mem_prod, mem_Ioo,
      mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨hs, hs0⟩
      exact ⟨‖s‖, Complex.arg s, ⟨norm_pos_iff.2 hs0, hs⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨a, b, ⟨ha, ball_image_subset⟩, rfl⟩
      have hn : ‖(a : ℂ) * Complex.exp (b * Complex.I)‖ = a := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
      refine ⟨by rw [hn]; exact ball_image_subset, fun h => ?_⟩
      rw [h, norm_zero] at hn
      exact ha.ne hn
  rw [himage]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

theorem removable_singularities_extension_removable_singularities_2 {f : ℂ → ℂ} {r : ℝ} {S : Set ℂ}
    (hS : ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S)
    (hf : DifferentiableOn ℂ f (ball 0 r \ S))
    (hb : ∀ s ∈ ball (0 : ℂ) r ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖f t‖ ≤ C) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧ ∀ s ∈ ball (0 : ℂ) r \ S, g s = f s := by
  classical
  refine ⟨fun s => if s ∈ S then limUnder (𝓝[≠] s) f else f s, ?_, fun s hs => by simp [hs.2]⟩
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hiso⟩ := hS s hs
  obtain ⟨δ₀, hδ₀, ball_radius_witness⟩ := Metric.isOpen_iff.1 isOpen_ball s hs
  by_cases hsS : s ∈ S
  · obtain ⟨ε', hε', C, hC⟩ := hb s ⟨hs, hsS⟩
    set δ := min (min ε ε') δ₀ with hδ
    have h_delta_4 : 0 < δ := lt_min (lt_min hε hε') hδ₀
    have h_delta_bound_4 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have delta_le_eps : δ ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
    have hδr : ball s δ ⊆ ball 0 r := (ball_subset_ball (min_le_right _ _)).trans ball_radius_witness
    have hsub : ball s δ \ {s} ⊆ ball 0 r \ S := fun t ht =>
      ⟨hδr ht.1, hiso t (ball_subset_ball h_delta_bound_4 ht.1) ht.2⟩
    have hd : DifferentiableOn ℂ (Function.update f s (limUnder (𝓝[≠] s) f)) (ball s δ) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds s h_delta_4) (hf.mono hsub)
        ⟨C, by
          rintro _ ⟨t, ht, rfl⟩
          exact hC t (ball_subset_ball delta_le_eps ht.1) ht.2⟩
    refine (hd.differentiableAt (ball_mem_nhds s h_delta_4)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s h_delta_4] with t ht
    by_cases height_one_spectrum_of_maximal : t = s
    · subst height_one_spectrum_of_maximal
      simp [hsS]
    · rw [Function.update_of_ne height_one_spectrum_of_maximal]
      simp [hiso t (ball_subset_ball h_delta_bound_4 ht) height_one_spectrum_of_maximal]
  · set δ := min ε δ₀ with hδ
    have h_delta_4 : 0 < δ := lt_min hε hδ₀
    have hnot : ∀ t ∈ ball s δ, t ∉ S := fun t ht => by
      by_cases height_one_spectrum_of_maximal : t = s
      · rwa [height_one_spectrum_of_maximal]
      · exact hiso t (ball_subset_ball (min_le_left _ _) ht) height_one_spectrum_of_maximal
    have hsub : ball s δ ⊆ ball 0 r \ S := fun t ht =>
      ⟨(ball_subset_ball (min_le_right _ _)).trans ball_radius_witness ht, hnot t ht⟩
    refine ((hf.mono hsub).differentiableAt (ball_mem_nhds s h_delta_4)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s h_delta_4] with t ht
    simp [hnot t ht]

theorem isolated_points_in_ball_are_countable {r : ℝ} {S : Set ℂ}
    (hS : ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S) :
    (ball (0 : ℂ) r ∩ S).Countable := by
  have hdisc : DiscreteTopology ↥(ball (0 : ℂ) r ∩ S) := by
    rw [discreteTopology_subtype_iff]
    intro s hs
    obtain ⟨ε, hε, hiso⟩ := hS s hs.1
    rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds s hε), self_mem_nhdsWithin] with t ht height_one_spectrum_of_maximal
    exact fun htS => hiso t ht.2 height_one_spectrum_of_maximal htS.2
  have : Countable ↥(ball (0 : ℂ) r ∩ S) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Set.to_countable _

theorem nonvanishing_near_origin {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hh : DifferentiableOn ℂ h (ball 0 r \ {0}))
    (h0 : ∃ ε > 0, ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → h t ≠ 0) :
    ∀ s ∈ ball (0 : ℂ) r, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → h t ≠ 0 := by
  obtain ⟨ε₀, hε₀, kernel_nonzero⟩ := h0
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    exact ⟨ε₀, hε₀, fun t ht height_one_spectrum_of_maximal => kernel_nonzero t height_one_spectrum_of_maximal (by simpa using ht)⟩
  have hU : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have han : AnalyticOnNhd ℂ h (ball 0 r \ {0}) := hh.analyticOnNhd hU
  have hsU : s ∈ ball (0 : ℂ) r \ {0} := ⟨hs, hs0⟩
  rcases (han s hsU).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
  · exfalso
    have cubic_diophantine_bound_for_helper_fn := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (punctured_ball_is_preconnected_removable_singularities_2 r) hsU hz
    set ρ := min ε₀ r / 2 with hρ
    have rho_pos : 0 < ρ := half_pos (lt_min hε₀ hr)
    have rho_lt_min : ρ < min ε₀ r := half_lt_self (lt_min hε₀ hr)
    have h_delta_bound_3 : (ρ : ℂ) ≠ 0 := by exact_mod_cast rho_pos.ne'
    have rho_pow_pos : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
    refine kernel_nonzero ρ h_delta_bound_3 (by rw [rho_pow_pos]; exact rho_lt_min.trans_le (min_le_left _ _)) (cubic_diophantine_bound_for_helper_fn ⟨?_, h_delta_bound_3⟩)
    rw [mem_ball, dist_zero_right, rho_pow_pos]
    exact rho_lt_min.trans_le (min_le_right _ _)
  · obtain ⟨U, hU, h_mem_set_5⟩ := Filter.eventually_iff_exists_mem.1 hnz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    exact ⟨ε, hε, fun t ht height_one_spectrum_of_maximal => h_mem_set_5 t (hball ⟨ht, height_one_spectrum_of_maximal⟩)⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.removable_singularities_2
