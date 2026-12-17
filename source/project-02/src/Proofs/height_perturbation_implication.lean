import Proofs.adelic_height_approximation

namespace bounded_height_framework.reduced_basis_valuation.Height

open lattice_reduction_core

theorem core_conjunction (t1 : lattice_reduction_implies_valuation_axioms_lattice_reduction_core_3) (t2 : lattice_reduction_implies_derivative_axioms_lattice_reduction_core_2) (bound_on_bind_one_pow_lie_lattice_entry_bounds : main_implication_3_lattice_reduction_core) (symplectic_action_implies_matrix_en : prop_i_lattice_reduction_core) (h1 : height_implication_chain_1) (h2 : height_implication_chain_2)
    (h3 : height_implication_chain_3) (h4 : covering_slice_implies_linear_substitution) (h5 : height_implication_chain_5) (reduction_coordinate_height_dichotomy : height_implication_chain_6) (h7 : height_implication_chain_7) (z_sub_x_ne_zero : height_degree_bounds)
    (h_sub_ne_zero : height_implication_chain_9) (eval_sum_result_2 : height_implication_chain_10) (hd_one_one : height_implication_chain_11) (h12 : prop_chain_to_height_implication_chain) (h13 : local_four_hypothesis_implication) (one_minus_s_sq : height_implication_chain_14)
    (h_pow_le_3 : height_implication_chain_15) (pow_k_eq_16 : prop_positivity) (c : conjecture_bundle_reduced_basis_valuation) (a : combined_axioms_bundle) (m : main_structure_reduced_basis_valuation) (f : differential_operator_structure)
    (b : valuation_growth_and_submultiplicativity) (s : frame_existence_property_reduced_basis_valuation) (u : delta_function_and_lacunary_formula) : nonnegativity_and_upper_bound :=
  have co := t1 c
  have ex := reduction_coordinate_height_dichotomy c a s b co (h1 c m f co (t2 c) (bound_on_bind_one_pow_lie_lattice_entry_bounds c co (t2 c))) (h3 c m f co (symplectic_action_implies_matrix_en c a m f) (h2 c m)) (h4 a)
  have fl := eval_sum_result_2 c a b (h5 a) ex (z_sub_x_ne_zero c a b co (h4 a))
  have coeff_lift_surjective := hd_one_one c a b (h5 a)
  have up := h12 u fl coeff_lift_surjective
  have sg := one_minus_s_sq (h_sub_ne_zero c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  pow_k_eq_16 a u up sg (h_pow_le_3 a b (h5 a) fl coeff_lift_surjective (h13 c a b u) sg)

end bounded_height_framework.reduced_basis_valuation.Height
