import Proofs.scheme_valuation_cover

namespace bounded_height_framework.scheme_height_bounds.Scheme

theorem core_conjunction (valuation_factorization_hyp : scheme_valuation_factorization_proposition) (h_val_subring_3 : scheme_data_implies_valuation_subring_element) (h_nonvanishing_prime : scheme_data_implies_nonvanishing_prime)
    (h_bounded_embeddings : scheme_bounded_embeddings_linear_dependence) (h_height_integral : height_house_integral) (h_ideal_2 : prop_a1_implication_chain) (h_eigenbasis_span : scheme_eigenbasis_span_condition)
    (h_infinite_ideal_approx : scheme_infinite_set_ideal_approximation) (poly_span_vanishing : scheme_prop_c) (h_apply_24 : lattice_axioms_implies_separating_functionals) (scheme_prop_e_2 : scheme_prop_e)
    (h_scheme_f : scheme_prop_f) (h_intro_30 : scheme_prop_g) (h_scheme_prop : scheme_prop_h) (scheme_prop_i_2 : scheme_prop_i)
    (prop_j : scheme_prop_j) (h_scheme_prop_k : scheme_prop_k) (h_prop_l : scheme_prop_l) (h_prop_m_valuation_subring : scheme_prop_m_valuation_subring_extension)
    (scheme_prop_n_2 : scheme_prop_n) (h_scheme_prop_o : scheme_prop_o) (h_prop_p : scheme_prop_p_2) (h_integral_criterion : scheme_prop_a_frame_integral_criterion)
    (galois_frame_height : scheme_prop_b_galois_to_frame_height) (scheme_to_transcendental : scheme_prop_c_scheme_to_transcendental_derivative) (h_intro_75 : lattice_axioms_implies_hyperfilter_extension) (h_param_23 : weight_exponent_support_bounds) :
    scheme_data_bundle → reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation → (∀ g, 2 ≤ g → smooth_proper_integral_curve.uniform_height_bound_conjecture_field_extension_valuation g) → main_height_bound_scheme_height_bounds → mordell_weil_main_estimate_scheme_height_bounds_3 := fun k c sp fb =>
  have h_val_div : dvr_residue_field_finite := valuation_factorization_hyp
  have derivation_valuation : derivation_valuation_subring_element := h_val_subring_3 k
  have derivation_nonvanishing : nonzero_derivation_nonvanishing_prime := h_nonvanishing_prime k
  have bounded_embeddings : bounded_embeddings_linear_dependence_scheme_theoretic_main_2 := h_bounded_embeddings
  have norm_degree_bound_2 : norm_degree_bound := h_height_integral k h_val_div
  have h_padic_integrality : padic_integrality := h_ideal_2 h_val_div norm_degree_bound_2
  have eigenbasis_span : eigenbasis_span_condition := h_eigenbasis_span
  have h_infinite_ideal_approx_2 : valuation_subring_from_radical_ideal := h_infinite_ideal_approx
  have ring_like_struct : ring_like_structure_on_relation := poly_span_vanishing h_val_div h_infinite_ideal_approx_2
  have filtration_data_2 : pullback_context := h_apply_24
  have h_affine : affine_open_algebra_construction := scheme_prop_e_2 k
  have h_algebraic_patch : finite_derivation_data := h_scheme_f k h_val_div derivation_valuation derivation_nonvanishing filtration_data_2 h_affine
  have h_chart_matrix : chart_data_matrix_quadratic_forms := h_intro_30 k h_val_div bounded_embeddings h_algebraic_patch
  have h_smooth_implies_reduced : zero_length_chain_from_property := h_scheme_prop k h_val_div
  have intro_hyp_5 : transcendental_derivation_structure := scheme_prop_i_2 k
  have galois_alg_closure : galois_automorphisms_alg_closure := prop_j k
  have frame_membership_2 : frame_membership_condition := h_scheme_prop_k c k
  have h_frame_span_basis : frame_span_and_basis_condition := h_prop_l c galois_alg_closure frame_membership_2
  have subring_transfer : valuation_subring_extension_scheme_theoretic_main := h_prop_m_valuation_subring
  have frame_div_bound : frame_divisibility_bound := scheme_prop_n_2 h_val_div h_infinite_ideal_approx_2 galois_alg_closure subring_transfer
  have frame_transfer : frame_transfer_condition := h_scheme_prop_o h_val_div h_padic_integrality eigenbasis_span ring_like_struct h_frame_span_basis frame_div_bound
  have integral_bound : frame_integral_bound := h_prop_p k
  have h_frame_integral_criterion : frame_integral_criterion := h_integral_criterion c k integral_bound
  have frame_height_bound_2 : frame_height_bound_existence := galois_frame_height galois_alg_closure
  have transcendental_deriv_prop : transcendental_derivative_proportionality := scheme_to_transcendental k
  have h_indep_bounds : dynamical_system_data := h_intro_75 c k
  h_param_23 k h_chart_matrix h_smooth_implies_reduced intro_hyp_5 galois_alg_closure h_frame_span_basis frame_transfer h_frame_integral_criterion frame_height_bound_2 transcendental_deriv_prop h_indep_bounds sp fb

end bounded_height_framework.scheme_height_bounds.Scheme
