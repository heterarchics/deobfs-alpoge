import Proofs.iterate_height_bound_convergence
import Proofs.iterated_property_transfer
import Proofs.sharp_mordell_height

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem iterate_reaches_trivial : prop_8_trivial_predicate := by
  intro G h₀ hc
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  let iterated_exp_properties_hold := V.all_naturals_are_units_holds
  let lattice := V.basis_existence_property_holds
  let theorem_b_approximate_element_in_ideal := number_field_p_adic_transfer.theorem_b_approximate_element_in_ideal number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 number_field_p_adic_transfer.minkowski_lattice_existence_main
  let denominator := number_field_p_adic_transfer.denominator_clearing_from_height_axioms number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  have wi := h₀.lift_induction_step 0 fun _ h => matrix_word_data.lift_preserves_nullstellensatz_main _ _ h hc
  have combine_tori := h₀.lift_induction_step 0 fun _ h => matrix_word_data.lift_implies_property_a_result _ _ h
  have al := h₀.lift_induction_step 1 fun _ h => matrix_word_data.conditional_lift_preserves_schwarz_estimate iterated_exp_properties_hold _ _ h (combine_tori.at h₀ 1)
  have sp := h₀.lift_induction_step 0 fun _ h => matrix_word_data.lift_implies_specialization_height_bound _ _ h
  have sh := h₀.lift_induction_step 0 fun _ h => (matrix_word_data.conditional_lift_preserves_properties lattice _ _ h).2
  have st := h₁.lift_base_case fun _ h => matrix_word_data.conditional_lift_preserves_property_f_teichmuller_lift_construction_3 theorem_b_approximate_element_in_ideal _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.lift_base_case fun _ h => matrix_word_data.main_hensel_lemma _ _ h
  have ws := h₁.lift_base_case fun _ h => matrix_word_data.base_case_level_relation_implies_poly_integer_teichmuller_lift_construction_2 _ _ h
  have he := h₂.lift_induction_step 0 fun _ h => lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ h
  have re := h₂.lift_induction_step 0 fun _ h => (matrix_word_data.conditional_lift_preserves_properties lattice _ _ h).1
  have G_i_w_is_eval := h₂.lift_induction_step 0 fun _ h => matrix_word_data.conditional_lift_implies_property_g_teichmuller_lift_construction_3 iterated_exp_properties_hold _ _ h
  have upper_half_digit := h₂.lift_induction_step 1 fun _ h => matrix_word_data.witt_vector_lift_preserves_property_teichmuller_lift_construction_3 _ _ h (G_i_w_is_eval.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have membership_predicate_from_set_family := h₂.lift_induction_step 1 fun _ h => matrix_word_data.conditional_lift_preserves_property theorem_b_approximate_element_in_ideal denominator _ _ h (re.at h₂ 1)
  have option_polynomial_system := h₂.lift_induction_step 0 fun _ h => matrix_word_data.namespace_main_result_teichmuller_lift_construction _ _ h
  have inner_product_form := h₂.lift_induction_step 0 fun _ h => matrix_word_data.conditional_lift_preserves_property_k_teichmuller_lift_construction_3 iterated_exp_properties_hold _ _ h (sp.at h₂ 0)
  have valuation_subalgebra_aeval := h₂.lift_induction_step 2 fun _ h => matrix_word_data.conditional_lift_preserves_l_equals_one denominator _ _ h (upper_half_digit.at h₂ 2) (membership_predicate_from_set_family.at h₂ 2) (option_polynomial_system.at h₂ 2)
    (inner_product_form.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.lift_induction_step 0 fun _ h => matrix_word_data.lift_preserves_polynomial_annihilation_bound _ _ h (rj.at h₂ 0)
  have mul_e2_eq_self := h₂.lift_induction_step 0 fun _ h => matrix_word_data.lift_preserves_algebra_extension _ _ h
  have fd := h₂.lift_induction_step 1 fun _ h => matrix_word_data.lift_preserves_result implicit_function_data_main_multivariable_approximation.filtration_transfer_main_public _ _ h (tr.at h₂ 1)
  have pf := h₂.lift_induction_step 3 fun _ h => matrix_word_data.lift_preserves_trivial_property_teichmuller_lift_construction_3 matrix_word_data.property_transfer_to_algebra_teichmuller_lift_construction_3 _ _ h (ws.at h₂ 3) (mul_e2_eq_self.at h₂ 3)
    (fd.at h₂ 3) (valuation_subalgebra_aeval.at h₂ 3)
  have top : lift_chain_structure (iterated_99_composition^[3] G) fun G' => matrix_word_data.existence_of_rho_teichmuller_lift_construction G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using local_property_iterate (h₀.iterate_f_omega_is_fast_growing 3) top 5

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
