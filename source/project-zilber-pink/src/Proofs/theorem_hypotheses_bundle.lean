import Proofs.flat_poly_structure
import Proofs.matrix_entry_transfer_bounds
import Proofs.zariski_density_main
import Proofs.lie_ideal_extension
import Proofs.subfield_degree_bounds
import Proofs.analytic_growth_bound
import Proofs.analytic_path_special_point
import Proofs.lower_bound_property
import Proofs.galois_fixed_point_bound
import Proofs.inductive_step_successor
import Proofs.automorphic_transfer_conditional
import Proofs.theta_measurable_inclusion
import Proofs.measurable_set_inclusion
import Proofs.automorphic_transfer_property
import Proofs.uniform_height_bound_asymptotic

set_option autoImplicit false
namespace diophantine_height_bound
open almost_complex_lattice_automorphic automorphic_transfer_framework
structure full_theorem_hypotheses_bundle : Prop where
  (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound) (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (lifted_char_poly_eval : automorphic_forms_lie_algebra.analytic_torsor_property) (en : theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim) (symplectic_block_from_XZ : A.six_condition_conjunction_structure) (map_to_V : analytic_coordinate_subalgebra.combined_structural_conditions_analytic_coordinate_subalgebra)
  (opaque_theorem_analytic_functions_and_invariant_measures : analytic_continuation_property_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (choice_cp_log_q_bound : sublattice_dimension_bound) (compact_intersection_finiteness_instance : compact_intersection_finiteness) (placeholder_lie_algebra_identities_and_trace_bounds_4 : finite_covering_property_automorphic_transfer_framework) (fin : bounded_lattice_enumeration) (bounded_search_existence : density_of_rational_ratio_points)
  (algebraicity_transfer : bounded_entry_prop) (min : extension_compatibility_property) (slice_by_index : finite_set_linear_traversal) (two : polynomial_step_bound) (finsupp_of_tuple : main_counting_bound_statement_automorphic_transfer_framework) (from_y : existence_of_structure_for_D) (placeholder_lie_algebra_identities_and_trace_bounds_3 : finite_epsilon_approximation_property) (placeholder_lie_algebra_identities_and_trace_bounds_2 : approximation_transfer_property_automorphic_transfer_framework) (dom : weight_inclusion) (aut : structural_axioms)
  (analytic_implies_invariance_instance : separation_and_eigenvalue_conditions) (den : nullstellensatz_closure) (property_linear_map_determinant_properties_2 : matrix_factorization_prop) (imaginary_part_invariance : decomposition_bound_prop) (divisor_monotone_value : prop_base_change_condition)
variable {k : ℕ} (b : full_theorem_hypotheses_bundle)
include b
theorem of_lb_and (lb : good_structure_bundle k) (gcd_variant_eq_1 : theta_series_lie_algebra.good_uniformization_hypotheses.finite_covering_existence_property k) : symplectic_structure k :=
  have monomial_to_poly := predicate_holds_for_all_naturals b.a
  have weighted_matrix_sum := combined_triangulation_field_degree_condition lb b.a b.x
  have cl := main_result_zariski_density_homogeneous lb b.a b.x b.y.wp b.y.wz b.st b.delta_eq_difference b.map_ofReal_formula b.lifted_char_poly_eval
  have equiv_gamma_in_lie_algebra := property_from_lower_bound lb b.a
  have al := secondary_result lb b.a b.x monomial_to_poly b.trace_nonneg_from_posdef b.l1 b.choice_q_H_pi_bound weighted_matrix_sum b.compact_intersection_finiteness_instance (main_result_99 lb b.a b.x b.from_a b.l1 b.choice_q_H_pi_bound weighted_matrix_sum cl equiv_gamma_in_lie_algebra)
  have as := lie_theoretic_nonvanishing_growth_bound b.a b.x b.symplectic_block_from_XZ gcd_variant_eq_1 b.en b.l1 b.m_divisible_by_three b.choice_cp_log_q_bound b.opaque_theorem_analytic_functions_and_invariant_measures
  have ju := analytic_path_special_point_under_full_hypotheses lb b.a b.x b.trace_nonneg_from_posdef b.l1 b.choice_q_H_pi_bound b.m_divisible_by_three monomial_to_poly as al
  have mk := section_property lb b.a b.y
  have nb := property_from_lb b.a b.x lb b.y b.choice_q_H_pi_bound b.placeholder_lie_algebra_identities_and_trace_bounds_3 b.placeholder_lie_algebra_identities_and_trace_bounds_2 b.from_y b.trace_nonneg_from_posdef b.placeholder_lie_algebra_identities_and_trace_bounds_4 b.l1 b.m_divisible_by_three monomial_to_poly weighted_matrix_sum al b.two ju b.finsupp_of_tuple
  ⟨lb, monomial_to_poly, weighted_matrix_sum, cl, equiv_gamma_in_lie_algebra, al, brumerkraemer_bound lb b.a b.from_a weighted_matrix_sum al, auxiliary_property_subfield_degree_bounds b.a b.x b.trace_nonneg_from_posdef b.l1 monomial_to_poly al, as, ju,
    non_special_implies_algebraic_closure lb b.a b.x b.from_a b.trace_nonneg_from_posdef b.l1 b.choice_cp_log_q_bound weighted_matrix_sum monomial_to_poly al, mk,
    fun S => lower_bound_implies_property lb b.a b.x b.y.conj b.trace_nonneg_from_posdef b.placeholder_lie_algebra_identities_and_trace_bounds_4 b.l1 b.choice_q_H_pi_bound b.m_divisible_by_three b.fin monomial_to_poly weighted_matrix_sum al b.bounded_search_existence b.algebraicity_transfer S (mk S), measurable_set_inclusion_from_theta_theta_operator_algebra_3 b.aut b.a b.x,
    measurable_set_inclusion_from_group_hypotheses lb b.a b.x b.map_to_V b.from_a b.trace_nonneg_from_posdef b.compact_intersection_finiteness_instance monomial_to_poly weighted_matrix_sum al b.dom b.aut b.analytic_implies_invariance_instance b.den b.property_linear_map_determinant_properties_2 b.imaginary_part_invariance, nb.1, nb.2⟩
theorem successor_x (f : symplectic_structure k) (f' : symplectic_structure (k + 1)) : descent_data_centralizer_adjoin_approximation (k + 1) :=
  have rel := main_result_65 f.lb b.a b.x b.y b.l1 f.weighted_matrix_sum f.alg b.bounded_search_existence b.two
  ⟨f', rel, lattice_relation_uniqueness f'.lb b.a b.x b.y b.from_a b.trace_nonneg_from_posdef b.l1 b.min b.slice_by_index f'.mod b.algebraicity_transfer rel f'.orbit_triviality f'.alg⟩
theorem and_for_large_k (hk : 8 ≤ k) (f : symplectic_structure k) (submonoid_element_is_nonsingular : good_triples_height.main_bessel_function_bound) (hb : good_triples_height.bounded_approximation_lie_algebra) (lc : ∀ g, good_triples_height.holds_for_all_matrices k g (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_property_height_bounds_and_theta_series_approximation g)) (S : zeta_measure_structure)
    (submatrix_reindex : satisfies_height_bound S) (sz : satisfies_height_growth_bound S) (product_sum_eval : sato_tate_condition_automorphic_transfer_framework S) (cast_to_complex : trivial_spectrum S) : property_diophantine_bound k S ∧ lie_ideal_chart_cover_axioms_bundle k S := by
  have inverse_map_roundtrip := main_result_with_height_bound f.lb b.a b.x (threshold_property_for_large_k submonoid_element_is_nonsingular hk) (uniform_bound_from_pointwise_diophantine_height_bound b.a.l lc) (uniform_height_bound_for_large_k hb (by omega)) b.divisor_monotone_value f.mod f.mod_witness f.auxiliary_result_J S (f.section_property S) (f.spec S) submatrix_reindex sz product_sum_eval cast_to_complex
  refine ⟨inverse_map_roundtrip, fun g M l a => ?_⟩
  have h3 := scaled_cardinality l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.jet_universe_contains_special_set g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, inverse_map_roundtrip g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end diophantine_height_bound
