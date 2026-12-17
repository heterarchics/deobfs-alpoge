import Proofs.safe_pair_computability

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel mv_poly_degree_monotonicity

theorem final_conclusion_chain_holds_height_bound_roth_theorem : mv_poly_degree_monotonicity := by
  intro T hK exponential_over_theta h_ideal_6 α _ R hR
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.repred_total_selection_2 (safe_pair_repred T hE) (safe_pair_exists T hK exponential_over_theta h_ideal_6 E)
  refine congr_arith_definability_transfer_2 (T.arith_def_axioms.any (R := fun (b : α × main_conjunction_structure) x => is_rational_over b.2 x)
    (T.arith_def_axioms.comp (zero_set_condition_is_relation T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp h_degree_bound_28 => ?_, fun o ho h_no_other => hno ⟨o, ho, h_no_other⟩⟩
    obtain ⟨θ, hθ⟩ := exists_root_of_nonzero_leading_coeff _ h_degree_bound_28.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (cons_nat θ x)
    refine ⟨h_degree_bound_28, hθ, ?_⟩
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    exact hx ((h_taylor_eq a x).2 ⟨fun j => (p.2.2.1.getD j []).val (cons_nat θ x) / p.2.2.2.1.val x, cubic_diophantine_bound_for_helper_fn⟩)
  · rintro ⟨o, ho, h_no_other⟩ hx
    exact hO o ho x ⟨h_no_other, (h_taylor_eq a x).1 hx⟩

end bounded_height_framework.algebraic_independence_bounding
