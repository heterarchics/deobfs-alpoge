import Proofs.frame_prop_axioms
import Proofs.lie_subalgebra_divisibility
import Proofs.lie_algebra_trace_bounds
import Proofs.lie_lattice_integer_mod
import Proofs.lie_lattice_centralizer
import Proofs.matrix_action_entry_bounds
import Proofs.lie_algebra_centralizer_bound
import Proofs.lie_lattice_entry_bounds_2
import Proofs.matrix_diophantine_approximation
import Proofs.gaussian_transform_class
import Proofs.entire_function_factorization
import Proofs.norm_bound_and_complexification
import Proofs.int_to_real_dense_embedding
import Proofs.dyadic_vanishing_approximation
import Proofs.orbit_counting_closure
import Proofs.triangular_independence
import Proofs.homogeneous_degree_instance
import Proofs.conjugate_norm_perturbation
import Proofs.det_norm_composition
import Proofs.bilinear_form_approximation_2
import Proofs.automorphism_extension
import Proofs.theta_series_bilinear_form
import Proofs.character_bilinear_form
import Proofs.torsion_zmod_classification
import Proofs.character_sum_bounds
import Proofs.log_bound_subspace_preservation
import Proofs.vanishing_submodule_shift
import Proofs.bilinear_form_exponential
import Proofs.bilinear_eigenvalue_chain
import Proofs.gaussian_sum_period_domain
import Proofs.theta_norm_integrality
import Proofs.block_matrix_bilinear_decomp
import Proofs.matrix_entry_projection_bounds
import Proofs.pair_matrix_bilinear
import Proofs.automorphism_specialization
import Proofs.gauss_sum_lattice_scaling

set_option autoImplicit false
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain

theorem recursive_finset : cumulative_implication_chain_structure where
  hA1 := bilinear_form_shift_operator.index_type_main_holds
  hA2 := bilinear_form_shift_operator.index_type_option_holds
  coeff_map_3 := bilinear_form_shift_operator.index_type_option_implies_zero_count_bound
  homogeneous_ideal_mem := bilinear_form_shift_operator.main_module_assembly
  ideal_to_etale := bilinear_form_shift_operator.norm_bound_implies_approximation_transfer
  hB1 := bilinear_form_shift_operator.kernel_symmetry_from_vanishing_derivatives
  etale_lifting_3 := bilinear_form_shift_operator.nonvanishing_and_symmetry_condition
  p_adic_instances := bilinear_form_shift_operator.homogeneous_degree_condition_instance
  integrality_adjoint_kernel := bilinear_form_shift_operator.weierstrass_prelim_decomposition_holds
  chain_link := bilinear_form_shift_operator.main_composition_implication
  valuation_compat_2 := bilinear_form_shift_operator.axiom_approximation_compatibility_holds
  spectrum_map_comp_3 := bilinear_form_shift_operator.hypothesis_implication_opaque
  edge_to_component := bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution
  monotone_growth_cond := bilinear_form_shift_operator.fiber_nonempty_from_hypothesis_group_action_analytic_solution
  lattice_domain_bound := bilinear_form_shift_operator.identity_principle_on_solution_set_bilinear_form_shift_operator
  implication_chain_4 := bilinear_form_shift_operator.period_domain_main_implication_chain
  valuation_bound_4 := bilinear_form_shift_operator.C_holds
  nonarch_absval_prop := bilinear_form_shift_operator.composite_implication_bilinear_form_shift_operator
  denom_clearing := bilinear_form_shift_operator.valuation_subspace_containment_implication
  bounded_integrality_2 := bilinear_form_shift_operator.eigenvalue_invariance_and_gamma_extension_chain
  hD0 _ := bilinear_form_shift_operator.zero_linear_map
  valuation_descend := bilinear_form_shift_operator.D.option_indexed_height_bound
  symmetric_von_mangoldt := bilinear_form_shift_operator.complex_sum_bounded_by
  hR1 := bilinear_form_shift_operator.height_one_real
  jac_det_field := bilinear_form_shift_operator.Z.integer_matrix_one
  hZ2 := bilinear_form_shift_operator.Z.total_scale
  hK0 _ := bilinear_form_shift_operator.kappa_injective
  lie_subalg_bound := bilinear_form_shift_operator.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2
  fourier_parity := bilinear_form_shift_operator.single_index
  implies_euclidean_plane _ _ := bilinear_form_shift_operator.e2
  lie_adj_intertwining := bilinear_form_shift_operator.g_inverse_lipschitz
  weight_decomp_proximity := bilinear_form_shift_operator.eventually_property_c_at_top
  valuation_integrality_spectral_2 := bilinear_form_shift_operator.bounded_height_and_index_main_implication
  hF0 := bilinear_form_shift_operator.f_i_nonzero
  spectrum_map_composition := bilinear_form_shift_operator.factorial_le_f
  zmod_two_2 := bilinear_form_shift_operator.factorial_R_le_F_R
  hD1 := D1_lt_d
  standard_rational_eval := period_domain_gaussian_sum_triple_product
  local_cont_diff_congruence := two_pow_d_le_D
  wronskian_valuation_bounds := submatrix_is_type_A
  term_vzvylp := pair_with_shift
  field_descent_to_valuation := eta2_over_eta3_cubed
  h_implication_3 := analytic_zeta_polynomial_dependence_result
  implication_chain_11 := integer_null_vector_existence_result
  gram_det_to_integrality := existence_bound_lie_auxiliary
  filtered_filtration := esymm_small_valuation_identity_gaussian_sum_period_domain
  h_derivation_bounds := T.main_hypotheses_implication_lie_lattice_entry_bounds
  h_quadratic_form_lattice_bounds := T.secondary_hypotheses_implication
  analytic_approx_3 := T.sum_deriv_f_eval
  hK1 := T.matrix_right_inverse
  iterated_tower_bounds_3 := T.auxiliary_main
  valuation_subring_integrality_8 := T.main_result_lie_lattice_entry_bounds_2
  implication_chain_10 := T.algebraic_independent_extension_to_complex_conclusion
  implies_chain_step := T.sum_bounded_by_next_growth
  cumulative_implication_4 := T.opaque_implication_3
  field_descent_to_polynomial := T.implies_four_properties
  valuation_power_ratio := T.implies_conjunction_of_properties
  h_main_hypotheses := conditional_main_property_a_unconditional
  main_transfer_congruence := opaque_conclusion_main_conditional_theorem
  hCX := bounded_specialization_main

theorem frame_properties (f : Frame) : bounded_N_property ∧ subspace_reduction ∧ (number_theoretic_transfer → trivial_spectrum) := min_add_x recursive_finset f

theorem bounded_integrality_of_pairing_holds : bilinear_form_shift_operator.bounded_integrality_of_pairing := recursive_finset.bounded_integrality_2 recursive_finset.hA1 (recursive_finset.implication_chain_4 recursive_finset.hA1 (recursive_finset.coeff_map_3 recursive_finset.hA2)
  (recursive_finset.chain_link recursive_finset.hB1 recursive_finset.etale_lifting_3 recursive_finset.p_adic_instances recursive_finset.integrality_adjoint_kernel) recursive_finset.spectrum_map_comp_3 (recursive_finset.edge_to_component recursive_finset.hA1)
  (recursive_finset.monotone_growth_cond recursive_finset.valuation_compat_2 (recursive_finset.edge_to_component recursive_finset.hA1)) recursive_finset.lattice_domain_bound) recursive_finset.valuation_bound_4
  (recursive_finset.nonarch_absval_prop recursive_finset.hA1 (recursive_finset.ideal_to_etale recursive_finset.homogeneous_ideal_mem)) (recursive_finset.denom_clearing recursive_finset.hA1)

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
