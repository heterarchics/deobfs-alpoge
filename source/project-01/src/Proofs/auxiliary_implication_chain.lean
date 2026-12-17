import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

theorem main_theorem_13 (hcard : variable_index_cardinality_cubic_bound) (hfb : product_valuation_bound_witt_vector_valuation_filtration_3)
    (select_local_pick_structure : polynomial_height_bounds_3) (hdb : main_valuation_bounds) (hln : ball_containment_degree)
    (derivation_valuation_transfer_from_hypotheses : cross_term_valuation_bound_witt_vector_valuation_filtration_3) (hgn : ball_containment_grade_bounds) (computable_bound_existence_established : polynomial_height_bounds_2_2) (h_remainder_30 : final_valuation_conclusion)
    (hfe : product_power_cancellation_witt_vector_valuation_filtration_3_2) (hfr : eval_polynomial_commute) (poly_subst_rename : polynomial_subst_rename_commute) (hasFDeriv_re_of_hasDerivAt : vector_substitution_evaluation)
    (hul : valuation_evaluation_identities) (huf : product_exponent_decomposition) (h_valuation_bounds : valuation_product_bounds)
    (h_u_le_pow13 : polynomial_degree_bound_evaluation) (h_u_fourth_bound : construction_degree_bound_property) (h_product_bound_5 : denominator_inverse) (hfp : field_membership_propagation)
    (hfd : embedded_vector_evaluation) (hfl : polynomial_evaluation_recovery) (hfc : ratio_formula_some_case) : auxiliary_implication_witt_vector_valuation_filtration_3 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_set_eq_singleton : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, fraction_surj⟩ := hdb hL hfb select_local_pick_structure s r D W T θ e t g φ P 𝓛 h_set_eq_singleton
  obtain ⟨-, -, hu, ratio_le_sum_cross, distance_triangle_ineq, delta_bound_hypothesis, hloc, hinv, multi_index_state_construction⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton
  obtain ⟨h_p_divides, cl_plus_aj_bound⟩ := h_remainder_30 s r D W T θ e t g φ P 𝓛 fraction_surj hu ratio_le_sum_cross distance_triangle_ineq delta_bound_hypothesis hloc hinv multi_index_state_construction
    (derivation_valuation_transfer_from_hypotheses hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton) (hgn hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton)
  refine ⟨variable_index_type_polynomial_variable_generators s r φ, inferInstance, delta_family P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_p_divides _ _ _, fun j f => cl_plus_aj_bound _ _, computable_bound_existence_established hL s r D W T θ e t g φ P 𝓛 h_set_eq_singleton⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have h_result_16 := h_valuation_bounds hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE
    have hu' := h_u_le_pow13 hfe hfr poly_subst_rename s r D W T θ e t g φ P 𝓛 h_set_eq_singleton fraction_surj R c x E hE
    refine ⟨build_evaluation_structure P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_result_16 f j⟩⟩⟩, hu'.1, hu'.2,
      h_u_fourth_bound hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton fraction_surj h_p_divides R c x E hE,
      h_product_bound_5 hfe s r D W T θ e t g φ P 𝓛 h_set_eq_singleton R c x E hE,
      hasFDeriv_re_of_hasDerivAt s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU left_kernel_of_one_minus_eps hE
    have hδ := hfd hfr poly_subst_rename s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hU left_kernel_of_one_minus_eps
    have hfl_result := hfl hfe hfr poly_subst_rename hfd s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hF hU left_kernel_of_one_minus_eps
    have hcol := hfc hfe hfr poly_subst_rename hfd s r D W T θ e t g φ P 𝓛 h_set_eq_singleton F c z hF hU left_kernel_of_one_minus_eps
    refine ⟨evaluate_at_element z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(hfl_result (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (hasFDeriv_re_of_hasDerivAt s r φ F 𝓛 c (evaluate_at_element z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (hfl_result (j.getD 0) f).1 o
      · exact (hfl_result (j.getD 0) f).2.1 l
      · exact (hfl_result (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (hfl_result (j.getD 0) f).2.2.2.1 o
    · simp [coeff_in_W_of_sum_mem, evaluate_at_element, ring_hom_from_pq]
    · simp [var_generator, evaluate_at_element, ring_hom_from_pq]

end bounded_height_framework_2.witt_vector_valuation_filtration
