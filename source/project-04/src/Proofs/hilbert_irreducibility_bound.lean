import Proofs.transcendence_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set MvPolynomial
theorem perm_from_sum_elim (V_from_conditions : transcendence_main_conjectures.bounded_degree_transfer_bounded_degree_family_properties) : transcendence_main_conjectures.approximation_germ_main := by
  rintro le ⟨G, cG, hG⟩ ⟨G', h_computable, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := def_reindex_slice le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, computable_quadratic_expression cm, fun n w hw k K _ _ _ _ z D property_transfer_to_module gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l norm_ratio_bound_special ge top => ?_⟩,
    ⟨_, h_computable.comp cc, fun k L _ _ _ _ _ σ N X ξ l norm_ratio_bound_special ge top W _ _ gt => card_bound_trivial fun j => ?_⟩⟩
  · have g := V_from_conditions k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ property_transfer_to_module (m n) (hm n).1
      ((hm n).2 k K property_transfer_to_module (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, transcendence_main_conjectures.span_power_intermediate_field.gt_degree_membership (derivation_approximation_framework.pred_intersection_iff.1 p), transcendence_main_conjectures.span_power_intermediate_field.gt_degree_membership (derivation_approximation_framework.pred_intersection_iff.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) norm_ratio_bound_special) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) norm_ratio_bound_special) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end transcendence_main_conjectures.computable_transcendence_bounds
