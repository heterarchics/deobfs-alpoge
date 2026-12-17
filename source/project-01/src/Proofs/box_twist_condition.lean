import Proofs.manifold_chart_structure
import Proofs.smooth_lift_fderiv

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem box_twist_len_condition_holds : extended_hypotheses_spectral_sl2_analytic_3 → moment_map_commutation_and_weight_conditions := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨one_le_I1, -, -, -, -, -, -, main_estimate_probabilistic_independence_bounds_2, open_ball⟩ := C.operator_lift_algebra n V G Z K
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := C.ring_hom_valuation_descend n V G Z
  obtain ⟨r1, -, real_inequality_convexity, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, eta2_over_eta3_cubed⟩ := C.field_torsion_bound n V G
  have sum_is_type_fn : ∀ {c : refined_local_solution_data n Z.M}, complex_differentiable_chart c → smooth_chart_with_positive_determinant c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : refined_local_solution_data n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, schanuel_constants μ c W x → ∀ᶠ y in 𝓝 (c x), G.bundle_endomorphism_rep (fun x => G.a_component (μ x)) c y = G.a_component (fderiv ℝ W y) ∧ G.bundle_endomorphism_rep (fun x => G.b_component (μ x)) c y = G.b_component (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((bound_on_bind_one_pow_height_bound_parameters c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (threshold_at_least_one_diophantine_approximation.well_defined_smooth_coefficients_and_intertwining G q.2.2).1,
      ((bound_on_bind_one_pow_height_bound_parameters c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (threshold_at_least_one_diophantine_approximation.well_defined_smooth_coefficients_and_intertwining G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.a_component μ s) x = G.a_component (μ x) (K.ι s x) := one_le_I1 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, sum_is_type_fn h.1, h.2.1, ((threshold_at_least_one_diophantine_approximation.cont_diff_G_component_1 G).contDiffAt.comp _ (threshold_at_least_one_diophantine_approximation.fderiv_comp_T_n h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.b_component μ s) x = G.b_component (μ x) (K.ι s x) := one_le_I1 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, sum_is_type_fn h.1, h.2.1, ((threshold_at_least_one_diophantine_approximation.cont_diff_G_component_2 G).contDiffAt.comp _ (threshold_at_least_one_diophantine_approximation.fderiv_comp_T_n h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have linear_factor_bound_expression_positivity : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := one_le_I1 _ (symplectic_action_implies_matrix_en _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (sum_is_type_fn hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (sum_is_type_fn hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : refined_local_solution_data n Z.M), complex_differentiable_chart c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.bundle_endomorphism_rep a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (sum_is_type_fn hc) y hy).1 a).2.1 _
  have e1 := fun s (c : refined_local_solution_data n Z.M) (hc : complex_differentiable_chart c) y (hy : y ∈ c.target) =>
    (C.weighted_finsupp_sum_def n V G _ y ((real_inequality_convexity _ ((K.range _).1 ⟨s, rfl⟩)).2 c (sum_is_type_fn hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.a_component μ (K.P.d_minus s))) c (c x) = G.rep (K.ι (K.P.d_minus (K.a_component μ s))) c (c x)
    rw [act (a := fun x => G.a_component (μ x)) a1 _ c h.1 _ m, (open_ball c _ h.1 _ m).1, (open_ball c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact threshold_at_least_one_diophantine_approximation.well_defined_ae G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.a_component (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.a_component μ s) - K.a_component μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.a_component μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, linear_factor_bound_expression_positivity, a1, a1, linear_factor_bound_expression_positivity]
    exact DFunLike.congr_fun (eta2_over_eta3_cubed (μ x)).1 (K.ι s x)
  · rw [main_estimate_probabilistic_independence_bounds_2, main_estimate_probabilistic_independence_bounds_2]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (eta2_over_eta3_cubed (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have term_inv := fun (c : refined_local_solution_data n Z.M) (hc : complex_differentiable_chart c) y (hy : y ∈ c.target) => (bound_on_bind_one_pow_height_bound_parameters c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.lift_operator (fun x => G.term_inv (w x)) s) x = G.term_inv (w x) (K.ι s x) := one_le_I1 _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, sum_is_type_fn h.1, h.2.1, ((threshold_at_least_one_diophantine_approximation.cont_diff_G_component_3 G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (term_inv c h.1))⟩)
  refine ⟨K.lift_operator fun x => G.term_inv (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.lift_operator (fun x => G.term_inv (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.a_component μ s)) c (c x) = G.rep (K.ι (K.P.d_minus (Y s) + Y (K.P.d_minus s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.a_component (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.term_inv (w x)) a3 _ c h.1 _ m, (open_ball c _ h.1 _ m).1, (open_ball c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    term_inv c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (threshold_at_least_one_diophantine_approximation.well_defined_ae G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.term_inv (w x)) a3 s c h.1 y q, term_inv c h.1 y q]))
end ideal_saturation_main_theorems.spectral_sl2_analytic
