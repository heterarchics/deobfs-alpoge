import Proofs.multivariable_approximation_2

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.factor_through_subvariety

variable {N M : ℕ}

theorem factor_through_subvariety_2 {S : Set (complex_vector_main_multivariable_approximation M)} (hS : star_closed_conic_set_def S) {F : ℂ → complex_vector_main_multivariable_approximation M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (formally_smooth_4 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → complex_vector_main_multivariable_approximation M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun homogeneous_form_eval_diophantine_approximation_main_2 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu homogeneous_form_eval_diophantine_approximation_main_2
      (mem_ball_self one_pos)
  have h_meromorphic_on : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, h_estimate_2⟩ := h_meromorphic_on.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hloc : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have h_mem_u := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 h_estimate_2) z h_mem_u
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub h_mem_u)] with z' h_coeff_eq_4 h2' h_g3_fixed
    refine ⟨?_, h_g3_fixed, formally_smooth_4 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra kernel_nonzero
    exact h_coeff_eq_4 ⟨ball_subset_closedBall h2', kernel_nonzero⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ insert 0 S := by
      filter_upwards [hloc z hz] with z' hz'
      obtain ⟨he, kernel_nonzero, opaque_X_property_from_group_data⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => kernel_nonzero (by rw [he, hP, zero_smul])
      have := hS.2.2 _ (opaque_X_property_from_group_data.resolve_left kernel_nonzero) (P z')⁻¹ (inv_ne_zero hP)
      rw [he, smul_smul, inv_mul_cancel₀ hP, one_smul] at this
      exact Or.inr this
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : g z ∈ insert 0 S := hS.2.1.mem_of_tendsto
      ((hga z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) homogeneous_form_eval_diophantine_approximation_main_2
    exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.resolve_left (hgne ⟨z, ball_subset_closedBall hz⟩)
  · intro z hz h_normalized_ratio
    have h_mem_u : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      exact hgne ⟨z, h_mem_u⟩ (funext fun i => not_not.1 fun h => cubic_diophantine_bound_for_helper_fn ⟨i, h⟩)
    have alg_elem_in_bot_over_alg_closed : ContinuousAt g z := (hga z h_mem_u).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub h_mem_u)).continuousAt
    have g_continuous_at : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp alg_elem_in_bot_over_alg_closed
    have h_continuous_at : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (g_continuous_at.eventually_ne hi)
    set μ : ℂ := F z i / g z i with h_mu_def
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((h_continuous_at.div g_continuous_at hi).smul alg_elem_in_bot_over_alg_closed).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hloc z hz, hgi] with z' hz' inv_mul_cancel_2
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self inv_mul_cancel_2, mul_one, he]
    have h_f_eq_enreal : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply h_normalized_ratio
      rw [h_f_eq_enreal, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [h_f_eq_enreal, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end bounded_height_framework.main_multivariable_approximation.factor_through_subvariety
