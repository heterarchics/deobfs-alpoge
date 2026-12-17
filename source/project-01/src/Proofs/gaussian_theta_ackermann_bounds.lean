import Proofs.gaussian_theta_bounds_4
import Proofs.exponential_bound_estimates
import Proofs.ackermann_growth_bounds_6
import Proofs.ackermann_growth_bound_3
import Proofs.ackermann_function_bound
import Proofs.bounded_fn_identity
import Proofs.pair_sum_bound

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds in
private theorem function_monotone_in_first_arg {r r' : ℕ} (h : r ≤ r') (x : ℕ) : shifted_ackermann r x ≤ shifted_ackermann r' x :=
  ack_mono_left (x + 5) h

open height_discriminant_degree_bounds in
theorem conditional_main_result_gaussian_theta_transformations (hD : bound_with_exponent_two_gaussian_theta_transformations_2) (hR : linear_bound_by_exponential_10)
    (hP : two_var_bound_by_exponential_10) :
    (height_bound_with_density fun g n d => ack 40 (g + n + d + 5)) ∧ existence_of_bounded_height_element ∧
      uniqueness_of_height_for_abelian_variety := by
  have hN := all_bounds_conjunction_established
  have h_fderiv_dot := (matrix_quadratic_forms_2.busy_beaver_growth_bounds).2.2 5 le_rfl
  have h_g_2 : ∀ g, 4 * matrix_quadratic_forms_2.def_factorial_power_bound g ≤ shifted_ackermann 4 g := hN.2.2.2.1
  have h_null_space_bound : ∀ g, matrix_quadratic_forms_2.four_times_factorial_power_bound g ≤ shifted_ackermann 10 g := fun g =>
    (h_g_2 g).trans (function_monotone_in_first_arg (by norm_num) g)
  refine ⟨bounded_growth_main_theorem main_theorem_bounded_growth (r := 25)
    bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results.height_bound_with_constants_property
    (main_bound_conclusion_gaussian_theta_transformations matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.1 matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.1
      (B := ceiling_function_nat) bounded_ceiling_implies_nonvanishing
      four_case_theta_transform_verification
      (twelve_case_automorphy_determinant_verification even_congruence_lattice_membership_consequence theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities)
      matrix_quadratic_forms_2.busy_beaver_growth_bounds.1.2.2)
    coefficient_identity_gaussian_theta_transformations genus_is_positive (fun _ _ hM hd => auxiliary_growth_implies_range_membership hM hd)
    matrix_quadratic_forms_2.degree_bound_explicit_formula_instance matrix_quadratic_forms_2.theta_ratio_linear_combination_property_proof
    matrix_quadratic_forms_2.rational_function_approximation_matrix_quadratic_forms_3 matrix_quadratic_forms_2.trivial_theorem_matrix_quadratic_forms (by norm_num)
    (fun g n => growth_bound_ackermann.bound_by_r_function_small (by norm_num) g n)
    (fun g n M d => growth_bound_ackermann.bound_by_r_function_large (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR h_null_space_bound g)
    (fun g => (h_g_2 g).trans (function_monotone_in_first_arg (by norm_num) g))
    (fun g => (hR g).trans (function_monotone_in_first_arg (by norm_num) g))
    (fun g M => (h_fderiv_dot.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (function_monotone_in_first_arg (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), existence_of_bounded_height_element_holds, uniqueness_of_height_for_abelian_variety_holds⟩
  gcongr
  exact_mod_cast function_monotone_in_first_arg (by norm_num) _

theorem unconditional_main_result_gaussian_theta_transformations :
    (height_discriminant_degree_bounds.height_bound_with_density fun g n d => ack 40 (g + n + d + 5)) ∧ existence_of_bounded_height_element ∧
      uniqueness_of_height_for_abelian_variety :=
  conditional_main_result_gaussian_theta_transformations bound_with_exponent_two_gaussian_theta_transformations_3 main_result_113 two_variable_exponential_bound

end bounded_height_framework_2.gaussian_theta_transformations
