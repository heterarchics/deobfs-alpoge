import Proofs.fisher_metric_correction

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace final_height_dichotomy
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem apply_vector (X : E n →L[ℝ] E n) (v : E n) : P_monotone_decreasing X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem sub_chart_transition_complex_linear_maps (X Y : E n →L[ℝ] E n) : P_monotone_decreasing (X - Y) = P_monotone_decreasing X - P_monotone_decreasing Y := ContinuousLinearMap.ext fun v => by
  simp only [apply_vector, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem add_chart_transition_complex_linear_maps (X Y : E n →L[ℝ] E n) : P_monotone_decreasing (X + Y) = P_monotone_decreasing X + P_monotone_decreasing Y := ContinuousLinearMap.ext fun v => by
  simp only [apply_vector, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem vanishes_on_special (h : commutes_with_I A) : P_monotone_decreasing A = 0 := ContinuousLinearMap.ext fun v => by
  rw [apply_vector, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem composition_chart_transition_complex_linear_maps (h : commutes_with_I A) (X : E n →L[ℝ] E n) : P_monotone_decreasing (A ∘L X) = A ∘L P_monotone_decreasing X := ContinuousLinearMap.ext fun v => by
  simp only [apply_vector, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem fderiv_satisfies {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : commutes_with_I (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem index_type_constructor {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : P_monotone_decreasing (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L P_monotone_decreasing (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := vanishes_on_special (fderiv_satisfies h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, sub_chart_transition_complex_linear_maps, add_chart_transition_complex_linear_maps, composition_chart_transition_complex_linear_maps (fderiv_satisfies a.differentiableAt), sub_eq_zero] at z
  rw [z, vanishes_on_special (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : refined_local_solution_data n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem chart_transition_eventually_equal (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : refined_local_solution_data n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem flat_set_fields (m : x ∈ c.source) (c' : refined_local_solution_data n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem chart_self_transition_is_identity (m : x ∈ c.source) : sqrt_eight_lambda_eta c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem triple_span_set (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((flat_set_fields m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (chart_transition_eventually_equal m (mem_chart_source _ x) c')
theorem c_prime_is_valid (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : eventually_differentiable (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := triple_span_set h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem parametrized_family_existence (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (h'' : complex_differentiable_chart c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    sqrt_eight_lambda_eta c' c'' (c' x) ∘L sqrt_eight_lambda_eta c c' (c x) = sqrt_eight_lambda_eta c c'' (c x) := by
  rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, (chart_transition_eventually_equal m m' c'').fderiv_eq, fderiv_comp (c x) ((flat_set_fields m c').symm ▸ (triple_span_set h' h'' m' m'').restrictScalars ℝ) ((triple_span_set h h' m m').restrictScalars ℝ), flat_set_fields m]
theorem weight_sum_equals_fderiv_ratio (p : complex_differentiable_chart (chartAt (E n) x)) (h : complex_differentiable_chart c) (h' : complex_differentiable_chart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : continuous_linear_map c (c x) ∘L toP c' (c' x) = sqrt_eight_lambda_eta c' c (c' x) := by
  rw [continuous_linear_map, toP, c.left_inv m, c'.left_inv m', parametrized_family_existence h' p h m' (mem_chart_source _ x) m]

theorem _root_.ideal_saturation_main_theorems.spectral_sl2_analytic.meromorphic_implies_analytic_chart_transition_complex_linear_maps : meromorphic_implies_analytic_spectral_sl2_analytic_2 → cochain_uniqueness := by
  intro and_of_pred n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : refined_local_solution_data n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L continuous_linear_map (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := index_type_constructor (and_of_pred n _ _ _ (c_prime_is_valid p p' m m')) (s.differentiableAt (by simp)) ((flat_set_fields m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [flat_set_fields m] at r
    have u : pullback_endomorphism (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L continuous_linear_map (k x) (k x x)) c (c z) = sqrt_eight_lambda_eta (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L sqrt_eight_lambda_eta c (k z) (c z) := by
      rw [pullback_endomorphism, c.left_inv m, ← weight_sum_equals_fderiv_ratio (Z.c_prime_is_valid z) p p' m m', ← weight_sum_equals_fderiv_ratio (Z.c_prime_is_valid z) p' p m' m]
      rfl
    rw [u, composition_chart_transition_complex_linear_maps (A := sqrt_eight_lambda_eta _ _ _) (fderiv_satisfies (triple_span_set p' p m' m)), show P_monotone_decreasing (_ ∘L sqrt_eight_lambda_eta c (k z) (c z)) = sqrt_eight_lambda_eta c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      parametrized_family_existence p p' p m m' m, chart_self_transition_is_identity m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : pullback_vector_field (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [pullback_vector_field, (k x).left_inv m, h _ _ _ _ z (q z) r, ← weight_sum_equals_fderiv_ratio (Z.c_prime_is_valid z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), sub_chart_transition_complex_linear_maps, ← a.2, ← b.2, ← sub_chart_transition_complex_linear_maps, pullback_endomorphism, pullback_endomorphism, pullback_endomorphism, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end final_height_dichotomy
end ideal_saturation_main_theorems.spectral_sl2_analytic
