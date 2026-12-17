import Proofs.cone_bound_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.analytic_continuity_and_localization

open bounded_height_framework_2.main_multivariable_approximation bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma punctured_nhds_in_closed_unit_ball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ t in 𝓝[≠] z, t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  let f : ℝ → ℂ := fun s => (1 - s) • z + s • w
  have hf : Continuous f := by fun_prop
  have rational_in_zmultiples_implies_zero : f 0 = z := by simp [f]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ closedBall (0 : ℂ) 1 ∧ f s ≠ z := by
    intro s hs
    refine ⟨(convex_closedBall (0 : ℂ) 1) hz hw (by linarith [hs.2]) hs.1.le (by ring), fun h => ?_⟩
    have : s • (w - z) = 0 := by
      have : f s - z = s • (w - z) := by simp only [f]; module
      rw [← this, h, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hs.1.ne' h1
    · exact hwz (sub_eq_zero.1 h1)
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, aeval_homogeneous_scaling_independence_valuation.mono fun s hs => (hmem s hs).2⟩
    rw [← rational_in_zmultiples_implies_zero]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (aeval_homogeneous_scaling_independence_valuation.mono fun s hs => (hmem s hs).1).frequently

private lemma sum_transpose_symplectic_identity_continuity {k : ℕ} : Continuous fun B : Fin k → complex_vector_main_multivariable_approximation N => quadratic_form_entry B := by
  unfold quadratic_form_entry
  refine continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Fin k → complex_vector_main_multivariable_approximation N => star (x a) ⬝ᵥ x b
  exact Continuous.dotProduct (by fun_prop) (by fun_prop)

theorem analytic_relation_holds_nearby (h_weight_bound_8 : weight_bound_properties) (C : Pair N n) {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hc : AnalyticOnNhd ℂ c (closedBall 0 1))
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X z) (c z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in 𝓝 z, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X t) (c t) := by
  have h_homogeneous_in_set : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → (∀ t ∈ closedBall (0 : ℂ) 1, f t = 0) → ∀ᶠ t in 𝓝 z, f t = 0 :=
    fun f hf h0 => hf.frequently_zero_iff_eventually_zero.1
      ((punctured_nhds_in_closed_unit_ball hz).mono fun t ht => h0 t ht)
  have h_not_in_ideal_3 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 (hX z hz)
  have coefficients_realizable_as_mvpolynomials : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_not_in_ideal_3 p
  have heq : ∀ j, ∀ᶠ t in 𝓝 z, MvPolynomial.eval (X t) (C.eqn j) = 0 := fun j =>
    h_homogeneous_in_set _ (coefficients_realizable_as_mvpolynomials _) fun t ht => (hB t ht).1.2 j
  have kernel_nonzero : ∀ᶠ t in 𝓝 z, X t ≠ 0 := (hX z hz).continuousAt.eventually_ne (hB z hz).1.1
  have hcc : ∀ j i, ContinuousAt (fun t => c t j i) z := fun j i =>
    (continuous_apply i).continuousAt.comp ((continuous_apply j).continuousAt.comp (hc z hz).continuousAt)
  have hcont : ContinuousAt (fun t => C.eval_variable_type (X t) (c t)) z := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Pair.eval_variable_type, Fin.cons_zero]
      exact continuousAt_pi.2 fun l => (coefficients_realizable_as_mvpolynomials _).continuousAt
    · simp only [Pair.eval_variable_type, Fin.cons_succ]
      refine continuousAt_pi.2 fun l => ?_
      simp only [eval_polynomial_family]
      exact tendsto_finsetSum _ fun i _ => (hcc j i).mul (coefficients_realizable_as_mvpolynomials _).continuousAt
  have gram_det_result : ∀ᶠ t in 𝓝 z, 0 < quadratic_form_entry (C.eval_variable_type (X t) (c t)) :=
    continuousAt_const.eventually_lt (sum_transpose_symplectic_identity_continuity.continuousAt.comp hcont)
      (((h_weight_bound_8 C.P (n + 1)).1 _).2.1.2 (hB z hz).2)
  filter_upwards [Filter.eventually_all.2 heq, kernel_nonzero, gram_det_result] with t h1 h3 h4
  exact ⟨⟨h3, h1⟩, ((h_weight_bound_8 C.P (n + 1)).1 _).2.1.1 h4⟩

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.analytic_continuity_and_localization
