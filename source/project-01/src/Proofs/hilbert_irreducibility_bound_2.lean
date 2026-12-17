import Proofs.transcendence_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set MvPolynomial
theorem perm_from_sum_elim (commutator_span : transcendence_main_conjectures.hilbert_irreducibility_degree_bound_transcendence_main_conjectures) : transcendence_main_conjectures.approximation_germ_main := by
  rintro le ⟨G, cG, hG⟩ ⟨G', h_computable_9, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := F_b_relation le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, ad_action_orthogonality cm, fun n w hw k K _ _ _ _ z D holds_commutation_under_algebra_map gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l bound_card_product_function_space ge top => ?_⟩,
    ⟨_, h_computable_9.comp cc, fun k L _ _ _ _ _ σ N X ξ l bound_card_product_function_space ge top W _ _ gt => main_result_3_2 fun j => ?_⟩⟩
  · have g := commutator_span k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ holds_commutation_under_algebra_map (m n) (hm n).1
      ((hm n).2 k K holds_commutation_under_algebra_map (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, transcendence_main_conjectures.span_power_intermediate_field.algebraic_elements_are_base (derivation_approximation_framework.pred_intersection_iff.1 p), transcendence_main_conjectures.span_power_intermediate_field.algebraic_elements_are_base (derivation_approximation_framework.pred_intersection_iff.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) bound_card_product_function_space) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) bound_card_product_function_space) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end transcendence_main_conjectures.computable_transcendence_bounds
