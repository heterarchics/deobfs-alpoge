import Proofs.local_analytic_factorization
import Proofs.reindex_chart_construction

open MvPolynomial MeasureTheory Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open reindex_chart_construction

theorem theorem_implies_variational_derivative : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.top_val J D.ϑ := fun o σ J J' _ _ D ok p U G G' P embed_real_vector ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.iterate_growth_properties σ J J' p U G G' P embed_real_vector ne
  refine ⟨fun i => swap_flag p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ swap_flag p finProdFinEquiv, β,
    fun i => ⟨(swap_flag p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.and_of_pred _ (s' hz)).comp ((swap_flag p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(swap_flag p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.open_cover_sets.2.1.prod g.open_cover_sets.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => reindex_map_injective_reindex_chart_construction _ a
  obtain ⟨pj, -, prod_type_decidable⟩ := ok (G' y) (o.zeta_theta_valuation_subring _ _ _ _ _ _ J' U G' embed_real_vector.top y hy)
  obtain ⟨prod_type_decidable, -⟩ := prod_type_decidable (G y) (P y) (embed_real_vector.patch y hy)
  have power_bound_formula : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.primitive_element σ J J' D ok p U G G' P embed_real_vector y hy).2]
  refine ((o.chart_integral_determinant_bounds _ _ D.𝒢 _ (D.K (G' y)) _ prod_type_decidable.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = proj_comp_distrib (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).eval_2 (RingHom.id ℂ) (β i) (Q i (w, y)) (main_result_6_2 (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨power_bound_formula i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ proj_comp_distrib '' span_set (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.trace_product_vanishing_contraction _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := fin2_decompose o.place_wise_height_bound g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := prod_type_decidable.2 c (fun w => Q i (w, y)) x (β i) c1 (matrix_divisibility_implies_subspace_preservation x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [lintegral_reindex_eqv finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((swap_flag p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (reindex_fderiv_pi_single finProdFinEquiv (Q i) y z (g.and_of_pred _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).eval_2 (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end ideal_saturation_main_theorems.spectral_sl2_analytic
