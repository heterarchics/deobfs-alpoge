import Proofs.number_field_height_structure
import Proofs.monomial_degree_bound

namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system

theorem min_one_property_algebraic_height_and_house_bound_2 : min_one_property_algebraic_height_and_house_bound_3 := fun F _ _ => bounded_height_framework.height_bound_monomial_system.unit_lower_bound F

theorem extended_degree_bound_at_least_five (d r : ℕ) : (5 : ℝ) ≤ extended_degree_bound d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ extended_degree_bound d r := by
    simp only [extended_degree_bound, base_degree_bound_algebraic_height_and_house_bound]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem extended_degree_bound_main_theorem (log_ratio_nonneg : min_one_property_algebraic_height_and_house_bound_3) (h_l1_norm_height : main_estimates_and_descent) (lambda_data : valuation_exponent_bounds) : height_bound_property_height_bound_monomial_system extended_degree_bound := by
  intro F _ _ d r hd hr δ x h_delta_nonneg hδ1 _ _ sieve_nonzero_cond h_det_norm_lower_bound
  subst hd
  have hl : 1 ≤ discr_log_bound_height_bound_monomial_system F := log_ratio_nonneg F
  have h5 : (5 : ℝ) ≤ extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F :=
    le_trans (extended_degree_bound_at_least_five _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, h_log_height_nonneg_2, hX1, h_span_bound, x_eq_phi_zero, indep_transfer_2⟩ := h_l1_norm_height F x δ h_delta_nonneg.le hδ1 sieve_nonzero_cond (le_trans h5 h_det_norm_lower_bound)
  obtain ⟨z, hz⟩ := lambda_data F r hr (δ / 2 ^ (finrank ℚ F + 2)) X h_log_height_nonneg_2 hX1 h_span_bound indep_transfer_2 (le_trans h_det_norm_lower_bound x_eq_phi_zero)
  exact ⟨diophantine_approximation_height_bounds.ht X, z, x_eq_phi_zero, hz⟩

theorem height_lower_bound_conclusion_theorem (polynomial_evaluation_main_result : polynomial_relations_hold) (hU : component_height_bounds) (hL : main_height_bound_prop) : height_lower_bound_conclusion := by
  intro F _ _ r hr δ X R h_subalgebra_le hg h_det_norm_lower_bound
  obtain ⟨cubic_diophantine_bound_for_helper_fn, h_cubic_bound_2, hunit, h_j_bound_5⟩ := hU F r hr X R h_subalgebra_le h_det_norm_lower_bound
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R h_subalgebra_le hg h_det_norm_lower_bound
  exact ⟨polynomial_evaluation_main_result F r R, ⟨hc, hm⟩, cubic_diophantine_bound_for_helper_fn, h_cubic_bound_2, hunit, h_j_bound_5, hnc, hlo, hhi⟩

theorem lambda_data_existence_from_resolution (hR : existence_of_good_record) (hS : height_lower_bound_conclusion) : valuation_exponent_bounds := by
  intro F _ _ r hr δ X h_log_height_nonneg_2 hX1 h_span_bound hg h_det_norm_lower_bound
  obtain ⟨R, h_subalgebra_le⟩ := hR F r hr X h_log_height_nonneg_2 hX1 h_span_bound
  exact ⟨solution_vector R, hS F r hr δ X R h_subalgebra_le hg h_det_norm_lower_bound⟩

theorem grand_assembly_extended_degree_bound (h_l_bound : height_axiom_system_algebraic_height_and_house_bound) (hMk : minkowski_existence) (h_log_norm_identity : height_log_norm_identity) (h_bound_34 : three_ideal_height_bound)
    (hSo : ideal_power_factorization_bound_algebraic_height_and_house_bound) (h_fiber_eq : bezout_coefficient_bound_algebraic_height_and_house_bound) (hHL : good_curve_structure) (hPN : mobius_height_function_bound) (h_transpose_commute : iterate_escape_bound) (polynomial_evaluation_main_result : polynomial_relations_hold)
    (h_height_bound_8 : height_properties_imply_mobius_bound_algebraic_height_and_house_bound_3) (h_l1_norm_height : main_chain_implication_algebraic_height_and_house_bound) (h_mem_4 : prop_chain_a_minkowski_to_diophantine) (hSp : prop_chain_b_ideal_factorization_to_span) (h_param_bound_4 : prop_chain_c_minkowski_to_unit_multiple)
    (h_height_bound_7 : diophantine_implication_chain_algebraic_height_and_house_bound) (hSU : hypothesis_implies_single_implication) (sl_condition : hypothesis_implies_main_height_bound) : height_bound_property_height_bound_monomial_system extended_degree_bound :=
  extended_degree_bound_main_theorem min_one_property_algebraic_height_and_house_bound_2 (h_l1_norm_height (h_height_bound_8 hHL) hPN h_transpose_commute)
    (lambda_data_existence_from_resolution (h_height_bound_7 (h_mem_4 hMk h_log_norm_identity h_l_bound) h_bound_34 (hSp hSo hMk h_l_bound) (h_param_bound_4 hMk h_l_bound) h_fiber_eq) (height_lower_bound_conclusion_theorem polynomial_evaluation_main_result (hSU h_l_bound) (sl_condition h_l_bound)))

end bounded_height_framework.F
