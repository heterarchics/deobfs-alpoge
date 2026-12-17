import Proofs.kahler_cone_potential

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.scalar_closure_local_factorization

variable {M : ℕ}

theorem scalar_closure_membership {S : Set (complex_vector_main_multivariable_approximation M)} (hS0 : (0 : complex_vector_main_multivariable_approximation M) ∉ S)
    (h_s_exists_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : complex_vector_main_multivariable_approximation M} (hu : u ∈ S) (ratio_le_sum_cross : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    exact hu0 (funext fun i => not_not.1 fun h => cubic_diophantine_bound_for_helper_fn ⟨i, h⟩)
  have tendsto_v : v i ≠ 0 := by
    intro tendsto_v
    apply ratio_le_sum_cross
    funext j
    have h := huv i j
    rw [tendsto_v, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact h_s_exists_2 u hu _ (div_ne_zero tendsto_v hi)

theorem factor_through_subvariety_2 {S : Set (complex_vector_main_multivariable_approximation M)} (hS0 : (0 : complex_vector_main_multivariable_approximation M) ∉ S)
    (h_s_exists_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → complex_vector_main_multivariable_approximation M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (formally_smooth_6 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → complex_vector_main_multivariable_approximation M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → complex_vector_main_multivariable_approximation M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun aeval_homogeneous_scaling_independence_valuation => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu aeval_homogeneous_scaling_independence_valuation
      (mem_ball_self one_pos)
  have h_meromorphic_on : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, h_estimate⟩ := h_meromorphic_on.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hfl_result : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have h_mem_u := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 h_estimate) z h_mem_u
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub h_mem_u)] with z' h_coeff_eq_13 h2' h_g3_fixed
    refine ⟨?_, h_g3_fixed, formally_smooth_6 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra kernel_nonzero
    exact h_coeff_eq_13 ⟨ball_subset_closedBall h2', kernel_nonzero⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have h_mem_u : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, h_special_derivation, h_intro_110, h_local_bound_3⟩ := hloc z (hsub h_mem_u)
    have alg_elem_in_bot_over_alg_closed : ContinuousAt g z := (hga z h_mem_u).continuousAt
    have aeval_homogeneous_scaling_independence_valuation : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [hfl_result z hz, nhdsWithin_le_nhds h_local_bound_3] with z' hz' hrel
      obtain ⟨he, kernel_nonzero, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => kernel_nonzero (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine scalar_closure_membership hS0 h_s_exists_2 h_intro_110 (hgne ⟨z, h_mem_u⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have h_eisenstein_data : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp h_special_derivation
      have den_inverse : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp h_special_derivation
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp alg_elem_in_bot_over_alg_closed
      have h_gj_eq_zero : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp alg_elem_in_bot_over_alg_closed
      exact (h_eisenstein_data.mul h_gj_eq_zero).sub (den_inverse.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (aeval_homogeneous_scaling_independence_valuation i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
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
      filter_upwards [hfl_result z hz, hgi] with z' hz' inv_mul_cancel_6
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self inv_mul_cancel_6, mul_one, he]
    have h_f_eq_enreal : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply h_normalized_ratio
      rw [h_f_eq_enreal, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [h_f_eq_enreal, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.scalar_closure_local_factorization
