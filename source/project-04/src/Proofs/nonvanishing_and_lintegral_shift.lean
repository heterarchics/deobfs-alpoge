import Proofs.sum_sq_norms_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

theorem nonvanishing_eventually_near_nonzero {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (kernel_nonzero : η t₀ ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) : ∀ᶠ s in 𝓝[≠] t, η s ≠ 0 := by
  have ha : AnalyticOnNhd ℂ η (ball 0 R) := hη.analyticOnNhd isOpen_ball
  rcases (ha t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected ht h h₀) kernel_nonzero
  · exact h

theorem local_nonvanishing_ball_extension {O : Set (complex_vector_main_multivariable_approximation n)} {h : complex_vector_main_multivariable_approximation n → ℂ} (hO : IsOpen O) (hh : DifferentiableOn ℂ h O)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) (kernel_nonzero : ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : ∃ v : complex_vector_main_multivariable_approximation n, ∃ ρ > (0 : ℝ), ∀ z ∈ closedBall ξ ρ,
      (∀ t ∈ ball (0 : ℂ) 2, z + t • v ∈ O) ∧ ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • v) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO ξ hξ
  obtain ⟨z₀, hz₀, h_ball_mem⟩ := (kernel_nonzero.and_eventually (ball_mem_nhds ξ (by positivity : 0 < ε / 4))).exists
  set w := z₀ - ξ with hw
  have hwn : ‖w‖ < ε / 4 := by simpa [hw, dist_eq_norm] using h_ball_mem
  have hmem : ∀ z ∈ ball ξ (ε / 2), ∀ t ∈ ball (0 : ℂ) 2, z + t • w ∈ O := by
    intro z hz t ht
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff] at ht
    calc ‖z + t • w - ξ‖ = ‖(z - ξ) + t • w‖ := by congr 1; abel
      _ ≤ ‖z - ξ‖ + ‖t‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < ε := by nlinarith [norm_nonneg t, norm_nonneg w]
  have neg_varpi_le_xi : ξ ∈ ball ξ (ε / 2) := mem_ball_self (by positivity)
  have hη : DifferentiableOn ℂ (fun t : ℂ => h (ξ + t • w)) (ball 0 2) :=
    hh.comp (by fun_prop) fun t ht => hmem ξ neg_varpi_le_xi t ht
  have aeval_height_bound_height_valuation_bounds := nonvanishing_eventually_near_nonzero hη (t₀ := 1) (by simp) (by simpa [hw] using hz₀) (t := 0) (by simp)
  obtain ⟨δ', h_delta_prime_bound, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 aeval_height_bound_height_valuation_bounds)
  set δ : ℝ := min 1 (δ' / 2) with hδ
  have h_delta_nonneg : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ < δ' := (min_le_right _ _).trans_lt (by linarith)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ t ∈ ball (0 : ℂ) 2, t * δ ∈ ball (0 : ℂ) 2 := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_delta_nonneg.le]
    nlinarith [norm_nonneg t]
  have h_deriv_bound_8 : ∀ᶠ z in 𝓝 ξ, ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • (δ : ℂ) • w) ≠ 0 := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun t ht => ?_
    have height_eq_one_when_in_ring : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    have hn : ‖t * δ‖ = δ := by rw [norm_mul, height_eq_one_when_in_ring, one_mul, Complex.norm_real, Real.norm_of_nonneg h_delta_nonneg.le]
    have opaque_X_property_from_group_data : ξ + t • (δ : ℂ) • w ∈ O := by
      rw [smul_smul]
      exact hmem ξ neg_varpi_le_xi _ (eval2_homogeneous_scaling_compatible_embedding_lifting t (by simp [height_eq_one_when_in_ring]))
    have hc : ContinuousAt (fun p : complex_vector_main_multivariable_approximation n × ℂ => h (p.1 + p.2 • (δ : ℂ) • w)) (ξ, t) :=
      ContinuousAt.comp (f := fun p : complex_vector_main_multivariable_approximation n × ℂ => p.1 + p.2 • (δ : ℂ) • w)
        (hh.continuousOn.continuousAt (hO.mem_nhds opaque_X_property_from_group_data)) (by fun_prop)
    refine hc.eventually_ne ?_
    have h0 : t * δ ≠ 0 := by rw [← norm_pos_iff, hn]; exact h_delta_nonneg
    simpa only [smul_smul] using hsub (t * δ) (by rw [mem_ball_zero_iff, hn]; exact hδ2) h0
  obtain ⟨ρ, hρ, h_eventually_5⟩ := nhds_basis_closedBall.eventually_iff.1
    (h_deriv_bound_8.and (ball_mem_nhds ξ (by positivity : 0 < ε / 2)))
  refine ⟨(δ : ℂ) • w, ρ, hρ, fun z hz => ⟨fun t ht => ?_, (h_eventually_5 hz).1⟩⟩
  rw [smul_smul]
  exact hmem z (h_eventually_5 hz).2 _ (eval2_homogeneous_scaling_compatible_embedding_lifting t ht)

theorem lintegral_translation_invariance {G : complex_vector_main_multivariable_approximation n → ℝ≥0∞} (hG : Measurable G) (v : complex_vector_main_multivariable_approximation n) (D : Set ℂ) :
    ∫⁻ z, ∫⁻ t in D, G (z + t • v) = volume D * ∫⁻ z, G z := by
  have hm : Measurable (Function.uncurry fun (z : complex_vector_main_multivariable_approximation n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : complex_vector_main_multivariable_approximation n × ℂ => p.1 + p.2 • v).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_add_right_eq_self, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [mul_comm]

theorem lintegral_translation_finite_ae {G : complex_vector_main_multivariable_approximation n → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ z, G z < ⊤)
    (v : complex_vector_main_multivariable_approximation n) (R : ℝ) : ∀ᵐ z, ∫⁻ t in ball (0 : ℂ) R, G (z + t • v) < ⊤ := by
  have hm : Measurable (Function.uncurry fun (z : complex_vector_main_multivariable_approximation n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : complex_vector_main_multivariable_approximation n × ℂ => p.1 + p.2 • v).measurable
  refine ae_lt_top hm.lintegral_prod_right ?_
  rw [lintegral_translation_invariance hG]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne hfin.ne

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
