import Mathlib
import Proofs.lie_subalgebra_lift
import Proofs.symmetric_matrix_chain
import Proofs.analytic_zariski_dense
import Proofs.directional_derivative_cocycle
import Proofs.polynomial_growth_subalgebra_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Core : Prop where
  u1 : beta_representation_prop
  double_submodule_via_product : analytic_implies_inverse_det_formula
  delta_x_expansion_sum : galois_sum_bound
  delta_eq_difference : s_unit_equation_bound
  prove_group_action_analyticity : analytic_implies_group_action_cocycle
  h_main_implication : main_implication_chain_lift_frame_transfer_2
  commutator_prop_imp : commutator_prop_implication
  block_sign_matrix : product_representation_implication
  hsum : block_diagonal_representation_extension
  main_norm_inequality_via_transport : trace_nonneg_with_commutator_condition_symmetric_matrix_foundation_3
  matrix_right_inverse : main_result_transcendence
  zero_bound_transfer_2 : zero_bound_transfer
  matrix_left_inverse : laplacian_implies_constancy
  analytic_image_bound_3 : analytic_image_bound
  unit_shift_lemma : image_bound_implies_coefficient_bound
  c0 : eigenvalue_bound_set
  symmetric_matrix_foundation_3 : analytic_inverse_function_theorem_symmetric_matrix_foundation_3
  local_solution : local_solution_from_hypotheses
  compact_solution_covering_2 : compact_solution_covering
  branch_covering : branch_covering_from_local_solution
  c1 : irreducibility_from_hypotheses_group_action_analytic_solution_2
  nonvanishing_foundation : nonvanishing_set_connected_symmetric_matrix_foundation
  connected_component : connected_component_from_hypothesis_group_action_analytic_solution
  fiber_nonempty_under_nonvanishing : fiber_nonempty_from_hypothesis_group_action_analytic_solution
  main_implies_analytic : main_hypothesis_implies_covering_group_action_analytic_solution
  covering_map_on_nonzero_locus_lemma : hypothesis_implies_covering_group_action_analytic_solution
  analytic_section_extension_lemma : hypotheses_implies_analytic_extension
  local_diffeo_consequences : local_diffeomorphism_consequences
  lift_implies_lift : lift_implies_path_lift
  analytic_section_implies_log_bound_2 : analytic_section_implies_log_bound
  symmetric_matrix : main_implication_chain_one_symmetric_matrix_foundation_3
  analytic_extension_2 : analytic_extension_of_constant
  main_implication_5 : main_implication_chain_two_symmetric_matrix_foundation
  nonvanishing_bound_abc : uniform_nonvanishing_bound_abc_approximation_bounds_2
  preserves_structure_2 : linear_map_preserves_structures
  lie_subalg_existence : lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3
  nilpotency_transfer_2 : lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2
  a3 : coeff_map_ideal_image
  h_const_prime_dim : constant_prime_factor_dim_on_preconnected_set
  dim_bound_implication_2 : dim_bound_implication
  ackermann_bound_by_A : etale_subring_valuation
  n0 : triangular_action_conditions
  n1 : height_bound_implications
  h_poincare : poincare_implication
  symmetric_matrix_found : dependence_from_independence_axioms_symmetric_matrix_foundation_2
  finite_algebraic_independence_extraction_symmetric_matrix_founda : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2
  common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3
  square_cubic_bound : derivative_from_independence_axioms
  triple_product_cubic_bound : hypotheses_implies_blowup_group_action_analytic_solution
  blowup_nonempty : hypotheses_implies_blowup_nonempty
  base_hypotheses_2 : base_hypotheses_a
  main_hypotheses_a_2 : main_hypotheses_a
  main_hypotheses_chain_one_2 : main_hypotheses_chain_one
  index_three : e_base_sequence
  symmetric_matrix_foundation : main_theorem_hypotheses_a_symmetric_matrix_foundation
  h_symmetric_matrix_2 : main_theorem_hypotheses_b_symmetric_matrix_foundation
  main_theorem_hypotheses : main_theorem_hypotheses_c
  bound_iterated : matrix_det_nonvanishing_convex_prop
  k_leq_R_bound : matrix_lie_algebra_extended_prop
  hypothesis_for_derivative_vanishing_2 : hypothesis_for_derivative_vanishing
  norm_slice_decomp_2 : norm_slice_decomposition
  t1 : hypotheses_for_monodromy
  t2 : iterated_tower_bounds
  sum_bounded_by_next_growth : main_composition_theorem_chain
structure presentation_data_descent_data_frobenius_lifting : Prop where
  analytic_exp_series : analytic_sum_exp_series
  implies_theta_analyticity_2 : implies_theta_analyticity
  rational_modular_growth : implies_rational_modular_growth
  analytic_rat_vanishing : analytic_rational_vanishing
  implies_modular_growth : implies_modular_growth_subalgebra
  height_bound_5 : growth_height_from_hypotheses
  commutator_e_d : commutator_relation_e_d
  proportional_forms : proportional_forms_from_hypotheses
  nondeg_matrix : nondegenerate_matrix_from_hypotheses_symmetric_matrix_foundation_2
  h_equivariant_matrix : equivariant_matrix_from_hypotheses
  det_identity_hypothesis : determinant_identity_from_hypothesis_symmetric_matrix_foundation_3
  ad_J_is_idempotent_cubed : injective_fderiv_from_hypotheses_symmetric_matrix_foundation_2
  double_poly_map : lifting_from_hypotheses_symmetric_matrix_foundation_3
  full : main_hypotheses_a_implies_conclusion_a
  symmetric_matrix_foundation_2 : main_implication_symmetric_matrix_foundation
  f1 : solve_linear_system
  f2 : zmod_two
  l_fixes_vector_c : analytic_section_implication
  bracket_c_a_zero : compactness_and_coefficient_bounds
  G_property_6 : open_set_ideal_implication

theorem Core.monomial_two_var (r : Core) : analytic_selection_on_convex_set :=
  main_theorem_application r.u1 r.double_submodule_via_product r.delta_x_expansion_sum r.delta_eq_difference r.prove_group_action_analyticity r.h_main_implication r.commutator_prop_imp r.block_sign_matrix r.hsum r.main_norm_inequality_via_transport r.matrix_right_inverse r.zero_bound_transfer_2 r.matrix_left_inverse r.analytic_image_bound_3 r.unit_shift_lemma r.nonvanishing_foundation r.fiber_nonempty_under_nonvanishing r.main_implies_analytic
    r.covering_map_on_nonzero_locus_lemma r.analytic_section_extension_lemma r.local_diffeo_consequences r.lift_implies_lift r.analytic_section_implies_log_bound_2 r.symmetric_matrix r.analytic_extension_2 r.main_implication_5 opaque_main_theorem_instance_symmetric_matrix_foundation lift_main_composition_instance r.nonvanishing_bound_abc r.preserves_structure_2 r.lie_subalg_existence analytic_continuation_implies_property_trivial
theorem Core.core_derives_rank_bound (r : Core) : main_rank_bound_statement :=
  main_theorem_symmetric_matrix_foundation_4 r.monomial_two_var r.u1 r.double_submodule_via_product r.delta_x_expansion_sum r.delta_eq_difference r.prove_group_action_analyticity r.h_main_implication r.c0 r.symmetric_matrix_foundation_3 r.local_solution r.compact_solution_covering_2 r.branch_covering r.c1 r.connected_component r.main_implies_analytic r.lie_subalg_existence r.nilpotency_transfer_2 r.a3
    r.h_const_prime_dim r.dim_bound_implication_2 r.n0 r.n1 r.h_poincare r.symmetric_matrix_found r.finite_algebraic_independence_extraction_symmetric_matrix_founda r.common_multiple_exists r.square_cubic_bound r.triple_product_cubic_bound r.blowup_nonempty r.base_hypotheses_2 r.main_hypotheses_a_2 r.main_hypotheses_chain_one_2 r.index_three r.symmetric_matrix_foundation r.h_symmetric_matrix_2 r.main_theorem_hypotheses r.bound_iterated
    r.k_leq_R_bound r.hypothesis_for_derivative_vanishing_2 r.norm_slice_decomp_2 r.t1 r.t2 r.sum_bounded_by_next_growth main_implication_chain_two_trivial main_composite_hypothesis_bundle_trivial alternative_composite_hypothesis_bundle_trivial
theorem Core.exists_intermediate_set (r : Core) : lie_subalgebra_prime_chain :=
  have h_main_implication := r.h_main_implication r.u1 r.delta_x_expansion_sum r.delta_eq_difference
  lie_subalgebra_prime_chain_result r.delta_x_expansion_sum h_main_implication (r.commutator_prop_imp r.u1 r.delta_x_expansion_sum h_main_implication) (r.main_implication_5 h_main_implication (r.main_implies_analytic (r.prove_group_action_analyticity r.u1))) r.nilpotency_transfer_2 r.h_const_prime_dim r.ackermann_bound_by_A

theorem main_construction_from_core (r : Core) (s : presentation_data_descent_data_frobenius_lifting) (p_adic_main_theorem : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (compatible_structure_canonical_family : self_referential_minimal_divisor_alt) (a2 : matrix_quadratic_form_bounds.differential_order) (a7 : holomorphic_approximation) (loc : jet_extension_local) (fill : analytic_zariski_dense_extension) :
    matrix_quadratic_form_bounds.good_uniformization_hypotheses ∧ matrix_quadratic_form_bounds.bounded_lattice_approximation :=
  have h_main_implication := r.h_main_implication r.u1 r.delta_x_expansion_sum r.delta_eq_difference
  have group_action_cocycle := r.prove_group_action_analyticity r.u1
  have local_solution := r.local_solution r.c0 r.symmetric_matrix_foundation_3
  have c := large_conjunction_conclusion p_adic_main_theorem compatible_structure_canonical_family a2 a7 loc r.u1 r.delta_x_expansion_sum r.delta_eq_difference group_action_cocycle h_main_implication r.nonvanishing_bound_abc r.preserves_structure_2 (r.dim_bound_implication_2 r.delta_x_expansion_sum) r.n0 s.analytic_exp_series s.implies_theta_analyticity_2 s.rational_modular_growth
    s.analytic_rat_vanishing s.implies_modular_growth s.height_bound_5 s.commutator_e_d s.proportional_forms s.nondeg_matrix s.h_equivariant_matrix s.det_identity_hypothesis s.ad_J_is_idempotent_cubed s.double_poly_map s.full hypotheses_b_holds hypotheses_c_holds hypotheses_d_holds
    hypotheses_e_instance hypotheses_f_conjunction hypotheses_g_conjunction main_result_statement
  ⟨secondary_result_statement compatible_structure_canonical_family r.delta_eq_difference r.nilpotency_transfer_2 (r.sum_bounded_by_next_growth r.delta_x_expansion_sum h_main_implication r.h_const_prime_dim) c.1 r.core_derives_rank_bound,
    main_theorem_symmetric_matrix_foundation_6 compatible_structure_canonical_family fill r.delta_eq_difference group_action_cocycle c.2.2 c.2.1 r.monomial_two_var r.exists_intermediate_set r.finite_algebraic_independence_extraction_symmetric_matrix_founda r.common_multiple_exists (r.c1 group_action_cocycle local_solution (r.branch_covering local_solution r.compact_solution_covering_2))
      (r.branch_covering local_solution r.compact_solution_covering_2) r.nonvanishing_foundation (r.connected_component group_action_cocycle) (r.main_implies_analytic group_action_cocycle) s.symmetric_matrix_foundation_2 s.f1 s.f2 s.l_fixes_vector_c combined_geometric_implication_symmetric_matrix_foundation_2 trivial_theorem_symmetric_matrix_foundation s.bracket_c_a_zero s.G_property_6
      main_implication_chain_trivially_holds⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
