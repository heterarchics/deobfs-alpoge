module
public import Proofs.torsion_point_height_bounds
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds main_result_and_hypothesis_chain

theorem weierstrass_points_galois_action_and_height_bound (hκ : modular_character_sum) (hρ : rep_mod_p_satisfies_condition) (hM : theta_series_modular_transformation_valuation_height_bounds_5)
    (hL : modular_form_discriminant_basis_valuation_height_bounds_5) (hI : modular_form_q_expansion) (hC : galois_equiv_modular_forms) (hT : eisstein_series_galois_action)
    (hE : elliptic_curve_height_bound_valuation_height_bounds_5_4) (hG : modular_form_sl2z_action) (hχ : additive_character_sums_zmod) (hV : character_sum_implication)
    (hF : valuation_nonvanishing_implication) (hP : det_two_by_two_zmod) (hB : quadratic_form_counting_bound_valuation_height_bounds_5_2) (hW : spectral_norm_inequality)
    (hU : theta_sum_and_bilinear_bound) (hA : theta_energy_estimates) (hθ : main_theorem_hypotheses_eleven) (hN : hypothesis_chain_for_height_bound)
    (hR : implication_to_conclusion_valuation_height_bounds_5) (loop : local_height_addition_formula) (change : variable_change_x_scaling) (basis : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (group : weierstrass_parametrization_surjective) (ratio : global_torsion_height_bound_valuation_height_bounds_5_3) : weierstrass_points_galois_action ∧ height_bound_disjunction :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem combined_conjecture_hypothesis_mod_p_torsion (hS : conditional_mod_p_galois_matrix) (hM : conditional_mod_p_torsion_field) (hN : mod_p_no_exceptional_torsion)
    (hE : prime_bound_weierstrass_curve) (hI : nonarchimedean_torsion_coordinate_bound) (hΛ : lattice_norm_and_truncation_bounds) (hH : weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2)
    (hC : weierstrass_torsion_coordinate_bound_chain_a) (hD : weierstrass_torsion_coordinate_bound_chain_b) (hV : matrix_set_size_bound_chain) (hR : matrix_column_space)
    (hF : linear_independence_existence_chain) (hP : weierstrass_differential_operator_2) (left_kernel_of_one_minus_eps : main_hypothesis_chain_e) (hL : main_hypothesis_chain_f)
    (strip : dirichlet_kernel_interpolation) (abbrev_polynomial_in_X : disk_analytic_bound) (weierstrass_norm_bounds : weierstrass_p_norm_exponential_bounds) (box : scaled_floor_index_approximation)
    (hA : exponential_bounds) (zero : subgroup_derivative_bound) (pair_AD_satisfies : existence_of_period_pair_valuation_height_bounds_5_2) (short : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2)
    (group : weierstrass_parametrization_surjective) (basis : p_torsion_product_number_field_valuation_height_bounds_5_3) (dichotomy : galois_group_eigenvalue_or_full)
    (dickson : galois_image_classification) : combined_conjecture_hypothesis :=
  have hd := hD group short hH hI (hC pair_AD_satisfies group short hΛ hH)
  hE (hM pair_AD_satisfies group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (left_kernel_of_one_minus_eps hP hd) (hA strip abbrev_polynomial_in_X (weierstrass_norm_bounds hΛ) box) zero) hN

theorem arithmetic_function_conclusion (hS : auxiliary_convergence_statement) (hI : height_bound_statement_valuation_height_bounds_5)
    (hF : large_prime_surjectivity_implies_full) (hE : combined_conjecture_hypothesis) (A : ℕ → ℕ) (hA : ∀ d, extended_graph_type d (1 / 100) (A d)) :
    effective_bound_property (fun d D => explicit_bound_formula_valuation_height_bounds_5_2 (10 ^ 700) 120 d (A d) D) ∧
      rational_effective_bound_property (explicit_bound_formula_valuation_height_bounds_5_2 (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end valuation_height_bounds_4
