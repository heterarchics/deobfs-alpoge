import Proofs.product_manifold_charts
import Proofs.chart_transition_composition
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.bounded_rational_combination
variable {n : ℕ} {Z X : compact_riemannian_manifold_data n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : refined_local_solution_data n Z.M} {c' d' : refined_local_solution_data n X.M} {z : Z.M} {f g : E n → ℂ}

theorem chart_det_nonzero (C : extended_hypotheses_spectral_sl2_analytic_3) (hc : complex_differentiable_chart c) (h : z ∈ c.source) : (to_matrix (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.germ_at_zero n).1 _ (inductive_hypothesis.toP_is_polar C hc h)).1, e] at p
  simp at p

theorem transition_jacobian_identity (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) : (to_matrix (ring_hom_prod_det_eq ψ z)).det * (to_matrix (toP c (c z))).det =
    (to_matrix (toP c' (c' (ψ z)))).det * (to_matrix (fderiv ℝ (implies_loc ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.germ_at_zero n).1 _ (inductive_hypothesis.is_polar C hψ z)).2.2.1, ← ((C.germ_at_zero n).1 _ (inductive_hypothesis.toP_is_polar C h.2.1 h.2.2.2)).2.2.1,
    inductive_hypothesis.F_b_relation C hψ h]

def flatness_data (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : refined_local_solution_data n Z.M) (c' : refined_local_solution_data n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (to_matrix (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (to_matrix (ring_hom_prod_det_eq ψ x)).det

theorem floor_div_unique (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, flatness_data ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, flatness_data ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (to_matrix (ring_hom_prod_det_eq ψ x)).det = 0) :
    (to_matrix (toP c' (c' (ψ z)))).det * (g (d z) / (to_matrix (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, h_nhds_self, -⟩ := k.self_of_nhds
  have h2 : eventually_differentiable (d' ∘ c'.symm) (c' (ψ z)) := inductive_hypothesis.eventually_differentiable_implies p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (inductive_hypothesis.non_degeneracy_transfer_matrix_transcendence C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (to_matrix (sqrt_eight_lambda_eta c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (inductive_hypothesis.complex_diff_implies_smooth C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (h_nhds_self.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (inductive_hypothesis.non_degeneracy_transfer_matrix_transcendence C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := chart_det_nonzero C q.2.1 q.2.2.2
  rw [(inductive_hypothesis.non_degeneracy_transfer_matrix_transcendence C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem poly_eq_on_dense (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end ideal_saturation_main_theorems.spectral_sl2_analytic.bounded_rational_combination

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open bounded_rational_combination Classical in
theorem implication_chain_computable_height_bounds_4_3 : extended_hypotheses_spectral_sl2_analytic_3 → meromorphic_implies_analytic_spectral_sl2_analytic_2 → jacobian_determinant_factorization_spectral_sl2_analytic := fun C and_of_pred n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : homogeneous_system_with_derivations ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, flatness_data ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [inductive_hypothesis.eval_polynomial_at hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (chart_det_nonzero C a.1 a.2.2.1) ?_⟩
    unfold pullback_scalar_scaled at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, transition_jacobian_identity C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (to_matrix (ring_hom_prod_det_eq ψ x)).det = 0 then 0 else f z (c z z) / (to_matrix (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (to_matrix (ring_hom_prod_det_eq ψ x)).det = 0
    · refine (inductive_hypothesis.eventually_eq_composition_chart (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((inductive_hypothesis.eventually_eq_composition_chart (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (to_matrix (ring_hom_prod_det_eq ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (to_matrix (fderiv ℝ (implies_loc ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((inductive_hypothesis.eval_polynomial_at hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (chart_det_nonzero C b.1 b.2.2.1), transition_jacobian_identity C o b, mul_eq_zero_iff_left (chart_det_nonzero C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (to_matrix (fderiv ℝ (implies_loc ψ (c z) (c' z)) y)).det) (c z z) :=
        and_of_pred n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => inductive_hypothesis.complex_diff_implies_smooth C e)
      filter_upwards [poly_eq_on_dense a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, inductive_hypothesis.chart_map_at_point s.2.2.1]
      exact floor_div_unique C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := chart_det_nonzero C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end ideal_saturation_main_theorems.spectral_sl2_analytic
