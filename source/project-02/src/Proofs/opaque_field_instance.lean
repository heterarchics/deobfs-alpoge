import Proofs.jacobian_chart_compatibility
import Proofs.laurent_order_independence
import Proofs.curve_lift_residue

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem opaque_prop_chain_one_holds : field_implication_seven_hypotheses_to := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨add_order_eq_n, sieve_nonzero_cond⟩ := linear_independence_distinct_orders.order_structure_of_reduction hS C hg hC hy hf
  obtain ⟨Cb, range_bdd_above, h_extend_be_eq, cb_ring_eq_const_map⟩ :=
    (hS.h_order_valuation (ResidueField O) g (hahn_series_map_lifting_residue.zmod_to_witt_cast_hom C.ring)).1 add_order_eq_n sieve_nonzero_cond
  obtain ⟨C', hC', -, mv_poly_bounded, hlift⟩ := complement_basis_lift_construction.lift_curve_matching_residue hS C hg hC hy Cb range_bdd_above h_extend_be_eq cb_ring_eq_const_map
  choose y y_hyp hyk using hlift
  have h_deg : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [step_function_structure_matrix_step_filtration_foundations.c, ← y_hyp]; rfl⟩
  obtain ⟨D, hD, hd_property, -, -⟩ :=
    (hS.ring_span_char K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) h_deg
  refine ⟨D, hD, by rw [hd_property]; exact mv_poly_bounded, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : step_function_structure_matrix_step_filtration_foundations K g => (E.f j).coeff n) hd_property
    simp only [step_function_structure_matrix_step_filtration_foundations.map] at this
    rw [← y_hyp j] at this
    simpa using this
  intro j w hw
  have := h_extend_be_eq j w hw
  simp only [step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
