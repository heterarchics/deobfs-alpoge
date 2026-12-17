import Proofs.good_valuation_transfer
import Proofs.abc_valuation_transfer
import Proofs.ideal_theory_extension
import Proofs.field_extension_finite_dim
import Proofs.main_implication_assembly
import Proofs.witt_vector_finite_automorphism

open derivation_approximation_framework.Top

namespace ideal_saturation_main_theorems.B

theorem ambient_hypotheses_bundle_holds : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer :=
  have o := sum_map_inl_x
  have u := irreducibility_data_holds
  have q := closure_axioms_instance_with_rings
  have y := resolution_implication_chain_instance
  have z := abc_conjecture_holds
  have l := diophantine_framework_witness
  have w := W.instance_ideal_theory_main
  have e := E.environment_data_instance.closure_under_arithmetic_2
  have coord_ratio_ext := y.resolve z
  have h_derivation_valuation := y.derivation_valuation_main_2 z o.derivation_axioms_2
  have h_measure_comparison := y.measure_comparison z (q.null o) (y.second_order_bound z)
  have h_prolif_weight := y.proliferation_weight (q.field_gen_discriminant o) (q.nonvanishing_density o) (y.second_order_bound z)
    (y.vanishing_divisibility z (y.vanishing_hom_set z (y.resolution_implies_bound z) (y.compactness_limit z))) (y.resolution_implication z)
  have dvr_char_range := q.dvr_characterization_of_range o
  have h_q_3 := q.noetherian_prop o u
  have h_quotient_apply_2 := q.derivation_preserves_integral_2 o u h_q_3
  have minimal_bound_result := q.c_prime_is_valid o u dvr_char_range h_q_3 h_quotient_apply_2
  have ha_witness_2 := q.rings o
  have h_aux_bound_3 := q.auxiliary_bound_g_squared o u
  have product_applied := q.product o u h_aux_bound_3
  have hRoot := q.root o u
  have q_eval_6 := q.valuation_transfer_6 o
  have h_q_bound_3 := q.fraction_ring_smooth o
  have q_applied_at_o_2 := q.local_ring_unit_property_2 o
  have h_cone_finite_vanishing := q.cone_finite_set_vanishing o
  have h_change_vars := q.change_of_variables_partition o
  have h_zero_monomial := q.null o
  have h_intro_var := q.option_eval_helper o
  have h_q_applied_3 := q.derivation_identity o h_intro_var
  have q_applied_2 := q.root_sep_bounds o h_change_vars h_zero_monomial h_q_applied_3
  have h_q_apply_15 := q.field_gen_discriminant o
  have h_q_apply_5 := q.nonvanishing_density o
  have h_q_bound := q.covering_basic_props o h_q_apply_5
  have h_triviality_inst := q.choose_subfamily o
  have h_connected := q.connected o
  have h_aeval_nonvanish := q.bounded o h_q_apply_15 h_q_bound h_triviality_inst h_connected h_measure_comparison
  have h_q_apply_25 := q.finite_witness o h_triviality_inst
  have h_q_apply_18 := q.scaling_pres_cond o h_q_apply_15 h_q_bound h_triviality_inst
  have h_map_complex := q.map_polynomial_to_complex o
  have h_q_apply_36 := q.proliferation_functoriality_2 o
  have h_locally_const := q.locally_constant_from_closed_fibers o h_q_apply_15 h_q_apply_5 h_prolif_weight
  have h_theta_diff_2 := q.line o h_q_apply_15 h_q_bound h_q_apply_5 h_triviality_inst h_prolif_weight
  have q_2 := q.proliferation_weight_bound o h_triviality_inst
  have h_q_apply2 := q.valuation_membership o ha_witness_2 h_triviality_inst h_locally_const h_theta_diff_2 q_2 h_q_apply_36
  have h_q_apply_30 := q.valuation_mem_alg_closed o h_map_complex h_q_apply_36 h_q_apply2
  have h_spec_ext := q.specialization_extension_property_valuation_independence_properties o u
  have h_q_applied_2 := q.valuation_descent o
  have h_q_apply_23 := q.h_subalgebra_smooth o
  have la := w.f_is_additive o e
  have decode_index := w.discrete_val_span o e la (w.alg_closed_nonvanishing o e la (w.degBound o e) (w.root_valuation_transfer_holds o e)
    (w.position o e (E.instance_C0.hilbert_nullstellensatz_2 o E.environment_data_instance)) (w.adjusted_value o e))
  have curry_pair := w.cut o e la (w.smooth_dim_one_implies_domain o e)
  ⟨o, u, minimal_bound_result, ha_witness_2, product_applied, hRoot, q_eval_6, h_q_bound_3, q_applied_at_o_2, coord_ratio_ext, h_cone_finite_vanishing, q_applied_2,
    h_q_apply_15, h_q_bound, h_triviality_inst, h_aeval_nonvanish, h_derivation_valuation, h_q_apply_25, h_q_apply_18, h_q_apply_30, h_spec_ext,
    dvr_char_range, h_q_3, h_quotient_apply_2, h_q_applied_2, h_q_apply_23,
    l.base_change_property o.sat o.gen o.cramer o.radical o.ideal_char_result o.factorial_from_nonvanishing o.solutions o.reg
      (l.graded_implies_smooth o.gen o.radical o.unit_ratio_nonvanishing o.factorial_from_nonvanishing o.solutions o.reg), derivation_frame_existence.instance_of_structure.glue, derivation_frame_existence.finitely_generated_over_q_implies_bounded_finite_dim, la,
    curry_pair, decode_index, w.order o e, w.inductive_step_prop o e la decode_index curry_pair (w.generator o e q_applied_at_o_2 (w.order o e)), valuation_ring_derivation_extension_main, valuation_ring_special_element_existence_main, derivation_vanishing_on_adjoin_main, valuation_over_or_comap_holds,
    height_transfer_through_algebraic_map_derivation_valuation_main_theorems, approximation_descent_theorem, top_derivation_valuation_main_theorems_12, fun k K _ c _ _ _ g => derivation_approximation_framework.valuation_transcendence_basis.witt_vector_finite_automorphism_implication unique_derivation_extension_main height_transfer_through_algebraic_map_derivation_valuation_main_theorems height_property_existence_and_transfer_theorem top_level_prop_7 graded_family_properties_theorem k K c g⟩

end ideal_saturation_main_theorems.B
