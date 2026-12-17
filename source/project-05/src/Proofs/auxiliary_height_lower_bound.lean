import Proofs.diophantine_height_resolution
import Proofs.monomial_degree_bound
import Proofs.house_function_bounds
import Proofs.minkowski_ideal_existence
import Proofs.ideal_multiplicity_norm
import Proofs.log_height_subadditivity
import Proofs.house_bound_power_basis

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

theorem height_lower_bound_via_auxiliary_structure (h_height_bound_14 : existence_of_good_record) (polynomial_evaluation_main_result : polynomial_relations_hold) (hB : coeff_extraction_log_bounds) (hN : auxiliary_degree_bound_prop)
    (hL : auxiliary_norm_lower_bound_prop) (hA : auxiliary_coefficient_bound_prop) : number_field_generator_property combined_degree_bound_root_height_bounds_3 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 h_deg a b hb hab h_det_norm_lower_bound
  subst hd
  obtain ⟨R, hR⟩ := h_height_bound_14 F q r G B a b hq hr hG hsq hB0 h_deg hb hab
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ := hB F q r G B a b R hq hr hB0 hR h_det_norm_lower_bound
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound⟩ := hN F q r G B a b R hq hr hB0 hR h_det_norm_lower_bound
  refine ⟨diophantine_approximation_height_bounds.ht ((a : F) / b), R.submodule_x G, R.integer_val, R.total_complexity_bound, R.height_component, R.scaled_evaluation_product_approximation_structure_definitions G,
    place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F, R.ratio_map G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) := by
    have : (1 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F := discriminant_log_bound_at_least_one_height_bound_monomial_system F
    positivity
  exact {
    rel := polynomial_evaluation_main_result F q r K' G B a b R hR
    double_variable_polynomial_map := hR.double_variable_polynomial_map
    coeff := h1
    abbrev_polynomial_in_X := ⟨R.coefficient_bound_C, R.poly_ring_elem, R.poly_field, rfl, hR.abbrev_polynomial_in_X⟩
    ne := ⟨hR.nonzero_bounds.1, hR.nonzero_bounds.2.1, hR.nonzero_bounds.2.2.1, h7, reduction_coordinate_height_dichotomy⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, h_det_norm_lower_bound⟩
    point := ⟨z_sub_x_ne_zero, h_sub_ne_zero⟩
    norm_a := eval_sum_result
    mean := ⟨n1, shift_two⟩
    beta := degree_triple
    core := square_cubic_bound
    lead := hL F q r K' G B a b R hq hr hB0 hR h_det_norm_lower_bound
    all := hA F q r K' G B a b R hq hr hB0 hR h_det_norm_lower_bound }

theorem grand_assembly_extended_degree_bound (h_mem_4 : auxiliary_approximation_existence_height_bound_framework_4) (hPL : height_lower_bound_from_upper_height_bound_framework_4) (hSC : infinite_place_poly_bounds)
    (hSA : shear_polynomial_properties) (main_implication_6 : substitution_preserves_squarefree) (h_cond_3 : substituted_coefficient_height_bound) (h_extra_63 : b_zout_identity_for_homogeneous) (hTS : evaluation_height_invariance)
    (h_eval_height : evaluation_height_substitution_invariance) (h_param_bound_4 : root_of_unity_approximation) (h_bound_47 : height_one_prime_valuations) (h_height_bound_23 : bivariate_house_mahler_bounds)
    (h_bound_41 : number_field_log_height_bounds) (hRE : shift_height_log_bounds) (polynomial_evaluation_main_result : polynomial_relations_hold) (hB : coeff_extraction_log_bounds) (hN : lattice_count_bound)
    (hL : height_place_norm_bounds) (hA : main_hypotheses_bundle_six_prop) : number_field_generator_property combined_degree_bound_root_height_bounds_3 :=
  height_lower_bound_via_auxiliary_structure
    (hRE (h_bound_41 h_mem_4 hPL hSC hSA h_cond_3 integral_element_height_axioms_hold) h_extra_63 hSA main_implication_6 hTS h_eval_height h_param_bound_4 h_bound_47 (splitting_polynomial_number_field ideal_power_factorization_bound_trivial minkowski_existence_holds integral_element_height_axioms_hold) bezout_identity_for_norm_derivative)
    polynomial_evaluation_main_result hB (hN h_height_bound_23 integral_element_height_axioms_hold) (hL integral_element_height_axioms_hold) (hA h_height_bound_23 integral_element_height_axioms_hold)

end bounded_height_framework.height_bound_framework
