import Proofs.diophantine_valuation_frame

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open main_approximation_theorem

structure cone_hypotheses : Prop where
  def_X : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation
  val : Val.entropy_admissibility
  valuation_main_theorems : Val.valuation_subring_membership_criterion_valuation_main_theorems
  place : main_hypotheses_bundle_main_approximation_theorem
  frame_extension : frame_extension_data_bundle
  local_det_bound : local_determinant_bound
  rat : scalar_compatibility_main_approximation_theorem
  scheme_data_property : Scheme.scheme_data_bundle
  change : smooth_proper_integral_curve.base_change_compatibility_condition
  trans_derivation : Scheme.transcendental_derivation_structure
  frame_integral_criterion_2 : Scheme.frame_integral_criterion
  is_galois_extension_galois_ring_of_integers : Scheme.galois_automorphisms_alg_closure
  frame_membership : Scheme.frame_membership_condition
  frame_span_basis : Scheme.frame_span_and_basis_condition
  lie_algebra_derivation : Scheme.valuation_subring_extension_scheme_theoretic_main
  transcendental_derivative_prop : Scheme.transcendental_derivative_proportionality
  frame_height_bound_3 : Scheme.frame_height_bound_existence
  sub_fin_succ : Scheme.dynamical_system_data
  torsor_construction : Scheme.chart_data_matrix_quadratic_forms
  frame_transfer_3 : Scheme.frame_transfer_condition
  zero_length_chain_from_property_result : Scheme.zero_length_chain_from_property

theorem core_conjunction (h_vanishing_criterion : theorem_type_1_lattice_reduction_implies_bounded) (h_val_matrix_sup : theorem_type_2_valuation_matrix_supremum) (bounded_eval_degree : theorem_type_3_bounded_eval_degree) (theorem_type_4_2 : theorem_type_4)
    (h_thm_type_5 : theorem_type_5) (h_cone_finite_vanishing : theorem_type_6) (h_premise_chain : prop_6_premise_chain) (theorem_type_8_2 : theorem_type_8)
    (h_dichotomy_4 : theorem_type_9_complex_integral_bound) (h_thm_type_10 : theorem_type_10) (lattice_val_compat : theorem_type_10_lattice_axioms_to_valuation_compat) (h_prop_implies_main : prop_implies_diophantine_approximation_main_8)
    (h_main_8_2 : prop_chain_to_diophantine_approximation_main_8_2) (h_intro_var_20 : prop_chain_to_diophantine_approximation_main_8_3) (h_main_8_4 : prop_chain_to_diophantine_approximation_main_8_4) (prop_scheme_implies_diophantine : prop_scheme_implies_diophantine_approximation_main_8_2)
    (h_prop_chain_2 : prop_scheme_chain_to_diophantine_approximation_main_8_2) (h_lattice_equiv : prop_chain_to_height_implication_chain) (h_triple_impl_a_to_v : prop_scheme_chain_to_diophantine_approximation_main_8_3) (scheme_diophantine_impl : prop_scheme_implies_diophantine_approximation_main_8_3)
    (h_exists_base : tower_bound_monotonicity) (h_scheme_chain_main : prop_scheme_chain_to_diophantine_approximation_main_8_4) (h_multi_implication : multi_implication_prop) (simul_height_bounds : statement_triple_implies_k)
    (h_long_chain : prop_long_chain_to) (h_longest_chain : prop_longest_chain_to) :
    cone_hypotheses → height_set_well_defined ∧ ((∀ g, 2 ≤ g → smooth_proper_integral_curve.uniform_height_bound_conjecture_field_extension_valuation g) → uniform_height_bound_statement_scheme_height_bounds → height_difference_bound_scheme_height_bounds_2) := fun g =>
  have h_parameters : bounded_by_Q := h_vanishing_criterion g.def_X g.val
  have h_sup_identity : valuation_matrix_supremum_identity := h_val_matrix_sup
  have h_eval_degree_bound : bounded_eval_degree_bound := bounded_eval_degree
  have h_main_bound_7 : nonarchimedean_valuation_bound_diophantine_approximation_main_8 := theorem_type_4_2 g.def_X g.val g.frame_extension.eq h_eval_degree_bound
  have density_approx : nonarchimedean_density_approximation := h_thm_type_5 g.val g.valuation_main_theorems h_main_bound_7
  have alg_dep_transcendence : vanishing_at_points := h_cone_finite_vanishing g.def_X g.val
  have is_convex_comb : is_convex_comb_tag := h_premise_chain
  have h_complex_bound : complex_embedding_bound := theorem_type_8_2 g.val h_main_bound_7 alg_dep_transcendence is_convex_comb
  have h_integral_bound_6 : complex_integral_bound := h_dichotomy_4
  have rational_scaling_bound_2 : rational_scaling_bound := h_thm_type_10 g.val h_complex_bound h_integral_bound_6
  have h_basis_decomp : has_basis_decomposition := lattice_val_compat
  have h_height_sum_bound : height_sum_bound_diophantine_approximation_main_8 := h_prop_implies_main g.place
  have lin_ind_det : linear_independence_determinant := h_main_8_2 g.def_X g.frame_extension.eq h_parameters h_sup_identity
  have h_val_deriv_bound : genus_bound_with_ratios := h_intro_var_20 g.place density_approx rational_scaling_bound_2 h_basis_decomp h_height_sum_bound lin_ind_det
  have frame_existence_2 : frame_existence_diophantine_approximation_main_8 := h_main_8_4 g.def_X g.rat
  have h_eval_compat : evaluation_compatibility_diophantine_approximation_main_8 := prop_scheme_implies_diophantine g.scheme_data_property
  have h_transfer : polynomial_valuation_transfer_diophantine_approximation_main_8 := h_prop_chain_2 g.def_X g.scheme_data_property g.trans_derivation g.frame_integral_criterion_2 h_eval_compat
  have h_bounded_height_8 : high_rank_index_type := h_lattice_equiv g.def_X g.place g.frame_extension g.local_det_bound h_parameters h_transfer
  have auto_ext_shift : frame_height_equivalence :=
    h_triple_impl_a_to_v g.def_X g.place g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_membership g.frame_span_basis g.lie_algebra_derivation g.transcendental_derivative_prop h_eval_compat
  have poly_solution_exists : exists_polynomial_solution := scheme_diophantine_impl g.scheme_data_property
  have h_base_2 : Base := h_exists_base g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ
  have h_frame_condition : valuation_frame_condition_diophantine_approximation_main_8 := h_scheme_chain_main g.def_X g.scheme_data_property g.trans_derivation g.torsor_construction g.frame_transfer_3
  have ram_data_heights : structure_embedding := h_multi_implication g.scheme_data_property g.place
  have height_bounds_7 : has_disjoint_union_axioms := simul_height_bounds g.change g.place h_val_deriv_bound auto_ext_shift ram_data_heights
  have h_height_wd : height_set_well_defined :=
    h_long_chain g.def_X g.change g.place h_val_deriv_bound frame_existence_2 h_bounded_height_8 auto_ext_shift poly_solution_exists h_base_2 ram_data_heights
  ⟨h_height_wd, h_longest_chain g.place g.zero_length_chain_from_property_result h_transfer auto_ext_shift h_base_2 h_frame_condition ram_data_heights height_bounds_7
    h_height_wd⟩

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
