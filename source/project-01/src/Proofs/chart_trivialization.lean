import Proofs.fisher_metric_correction
import Proofs.normalized_projection_continuity

noncomputable section
open Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem chart_construction_from_trivialization_spectral_sl2_analytic_2 : chart_construction_from_trivialization_spectral_sl2_analytic_3 := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, place_wise_height_bound.normalized_domain_open l g.open_cover_sets.1, fun q => L (place_wise_height_bound.hermitian_norm l q), L.continuous.comp_continuousOn ((place_wise_height_bound.matrix_normalized_continuous l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have and_of_pred : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.and_of_pred (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := place_wise_height_bound.fin2_decompose (pj := proj_comp_distrib) (fun _ _ _ => rfl) l (C := span_set (G t)) (p := fun y => P (y, t)) g.open_cover_sets.1 g.open_cover_sets.2.1 ne L
    (fun y q => (and_of_pred y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => place_wise_height_bound.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.mvpoly_eq_sum_monomials_from_support t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨matrix_divisibility_implies_subspace_preservation x, ((four_element_fin_vector _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.open_cover_sets.2.1.mem_nhds r] with y s
  refine ⟨⟨and_of_pred y s, place_wise_height_bound.injective_linear_preserves_rank l L (and_of_pred y s) ?_⟩, (g.mem y s t m).1.1, four_element_fin_vector y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.open_cover_sets.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
