import Proofs.product_manifold_charts
import Proofs.chart_transition_composition
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.analytic_trivialization_and_metric
variable {n N : ℕ} {Z : compact_riemannian_manifold_data n} {e : Z.M → sq_matrix N} {c c' : refined_local_solution_data n Z.M} {q q' : E n → E N} {x : Z.M} {y : E n}

theorem ratio_in_field (cl : homogeneous_fiber_properties) (a : AnalyticAt ℂ q y) (a' : AnalyticAt ℂ q' y) (h : ∀ᶠ z in 𝓝 y, q z ≠ 0 ∧ q' z ≠ 0 ∧ proj_comp_distrib (q z) = proj_comp_distrib (q' z)) :
    ∃ s : E n → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q' z = s z • q z := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.self_of_nhds.1
  have b := analyticAt_pi_iff.1 a l
  refine ⟨fun z => q' z l / q z l, (analyticAt_pi_iff.1 a' l).fun_div b hl, ?_⟩
  filter_upwards [h, b.continuousAt.eventually_ne hl] with z u v
  obtain ⟨t, t0, w⟩ := (((cl N Empty Empty.elim (q z)).2.2.2.1 u.1).2.2 _ u.2.1).1 u.2.2
  have : q' z l / q z l = t := by rw [w, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ v]
  rw [this]
  exact ⟨t0, w⟩

theorem ev (h : local_analytic_factorization_spectral_sl2_analytic e c q x) : ∀ᶠ x' in 𝓝 x, local_analytic_factorization_spectral_sl2_analytic e c q x' :=
  ((c.open_source.eventually_mem h.2.1).and ((c.continuousAt h.2.1).eventually h.2.2.eventually_nhds)).mono fun _ a => ⟨h.1, a⟩

theorem val (h : local_analytic_factorization_spectral_sl2_analytic e c q x) : (AnalyticAt ℂ q (c x) ∧ q (c x) ≠ 0) ∧ proj_comp_distrib (q (c x)) = e x := by
  obtain ⟨a, b, d⟩ := h.2.2.self_of_nhds
  rw [c.left_inv h.2.1] at d
  exact ⟨⟨a, b⟩, d⟩

theorem and_of_pred (o : base_hypotheses_spectral_sl2_analytic_2) (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : AnalyticAt ℂ (c' ∘ c.symm) (c x) :=
  o.torus_integral_analyticity n _ _ _ (inductive_hypothesis.eventually_differentiable_implies m (by
    filter_upwards [c.open_source.mem_nhds m, c'.open_source.mem_nhds m'] with z h3 h4
    exact (inductive_hypothesis.non_degeneracy_transfer_matrix_transcendence o.toconclusion_hypotheses.tofull_hypotheses.toextended_hypotheses_spectral_sl2_analytic_3 h h' h3 h4).1))

theorem sigma_fst_is_type_fn (o : base_hypotheses_spectral_sl2_analytic_2) (h : local_analytic_factorization_spectral_sl2_analytic e c' q x) (hc : complex_differentiable_chart c) (m : x ∈ c.source) : local_analytic_factorization_spectral_sl2_analytic e c (fun z => q ((c' ∘ c.symm) z)) x := by
  refine ⟨hc, m, (c.eventually_nhds _ m).2 ?_⟩
  filter_upwards [ev h, c.open_source.mem_nhds m] with z a b
  have t : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv b)
  refine ⟨AnalyticAt.comp_of_eq (val a).1.1 (and_of_pred o hc h.1 b a.2.1) t, ?_⟩
  rw [t, c.left_inv b]
  exact ⟨(val a).1.2, (val a).2⟩

theorem computable_binary_composition_computable_function_closure_5 (o : base_hypotheses_spectral_sl2_analytic_2) (cl : homogeneous_fiber_properties) (h : local_analytic_factorization_spectral_sl2_analytic e c q x) (h' : local_analytic_factorization_spectral_sl2_analytic e c' q' x) :
    ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧ ∀ᶠ z in 𝓝 (c x), s z ≠ 0 ∧ q' ((c' ∘ c.symm) z) = s z • q z :=
  have k := sigma_fst_is_type_fn o h' h.1 h.2.1
  ratio_in_field cl (val h).1.1 (val k).1.1 ((h.2.2.and k.2.2).mono fun _ a => ⟨a.1.2.1, a.2.2.1, a.1.2.2.trans a.2.2.2.symm⟩)
end ideal_saturation_main_theorems.spectral_sl2_analytic.analytic_trivialization_and_metric
