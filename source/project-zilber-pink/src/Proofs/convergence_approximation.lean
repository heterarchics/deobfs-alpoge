import Proofs.imaginary_part_bound
import Proofs.parameter_relation_monotone
import Proofs.bounded_degree_diophantine

set_option autoImplicit false
namespace theta_series_lie_algebra.height_bound_and_fiber_analysis
open matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation good_triples_height

theorem main_convergence_approximation_result (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (p1 : linear_recurrence_and_polynomial_bounds.poly_q)
    (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (re : number_theoretic_transfer.norm_torsion_bound) (lt_def_2 : number_theoretic_transfer.transcendence_basis_auxiliary_polynomial) (op : number_theoretic_transfer.embedding_continuity) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (integer_null_vector_existence_result : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds)
    (f2 : bilinear_form_shift_operator.zmod_two) (c1 : bilinear_form_shift_operator.zero_sum_existence) (X : B.growth_data_sorting_network_permutation_bounds) (card_bound_2 : pair_product_compatibility_axioms) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (hq : ∀ g M, 0 < M → ∀ U, U ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property U)
    (finite_ideal_generator_completeness_group_representation_bounds : finite_ideal_generator_completeness_good_triples_height) (lc : good_triples_height.L.bounded_degree_bound_diophantine_approximation_bounds_2) :
    ∀ g M, OpSubgroupStructure 8 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → algebraic_closure_interpolation_property g r M (approximation_growth_bounds.E 42 R) := fun g M lv r R amf_construction => by
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans lv.2⟩
  have hR : approximation_growth_bounds.growth_param_conditions R := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).pure.1.1.tower_one_lower_bound.mono amf_construction.1
  refine main_conclusion_under_all_hypotheses delta_eq_difference group_action_cocycle h_main_implication c0 ci c2 p1 block_embed h3 re lt_def_2 op analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result f2 c1 X card_bound_2 (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b) (hq g M lv.1) finite_ideal_generator_completeness_group_representation_bounds choice_H_plus_one_le_2_b amf_construction ?_
  rw [← approximation_growth_bounds.E_add_cancel 40 1]
  exact lc _ M lv.doubling _ _ ⟨approximation_growth_bounds.le_R_implies_le_E 1 amf_construction.1, (add_add_add_comm g g r r).trans_le (good_triples_height.R.sum_k_n_le_F_R hR amf_construction.2 amf_construction.2)⟩
end theta_series_lie_algebra.height_bound_and_fiber_analysis
