import Proofs.directional_derivative_analytic
import Proofs.projection_intertwining

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.Ab
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {y : vec_2 D.n ℝ} {f : function_fin_to_complex D}

theorem binomial_sum_inequality (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : structure_nonempty_galois_descent_framework := fun D => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨G, h⟩ := transfer_structure_congruence.Ab.apply_group_element_at_index c hc ce matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem chart_tendsto_point (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.analytic.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v boolean_component_weight => (c.bij.1 v boolean_component_weight).1⟩
theorem eigenvalue_iff_charpoly_root (h : y ∈ D.X) {p : vec_2 D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (chart_tendsto_point c h).eventually a, fun a => (((c.analytic.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem analyticity_chart_equivalence (h : y ∈ D.X) : analytic_at_point_galois_descent_framework D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations c.B.mulVecLin _) b).congr
      ((((eigenvalue_iff_charpoly_root c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem affine_set {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected w_of_WEx_identity
    ((((s w_of_WEx_identity).1.continuousAt.eventually_ne w_of_EE_identity).and (isOpen_ball.eventually_mem w_of_WEx_identity)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem minimal_primes_degree_bound (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) : analytic_function_axioms := fun D f => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨-, -, -, -, m⟩ := product_height D c
  refine ⟨(m f).trans ⟨fun a y h => (analyticity_chart_equivalence c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((analyticity_chart_equivalence c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (analyticity_chart_equivalence c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.analytic.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.analytic.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (analyticity_chart_equivalence c e.2).2 e.1, fun g b e => (affine_set a ((analyticity_chart_equivalence c h).1 b) ((eigenvalue_iff_charpoly_root c h).1 e)).imp
          (eigenvalue_iff_charpoly_root c h (p := fun x => f x = 0)).2 (eigenvalue_iff_charpoly_root c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (analyticity_chart_equivalence c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (analyticity_chart_equivalence c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.analytic.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((eigenvalue_iff_charpoly_root c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end almost_complex_lattice_automorphic.galois_descent_framework.Ab
