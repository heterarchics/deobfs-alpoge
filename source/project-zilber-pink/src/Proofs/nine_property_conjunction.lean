import Proofs.valuation_preservation_lie
import Proofs.symmetric_alg_coefficients

set_option autoImplicit false
namespace theta_series_lie_algebra.C

theorem extract_fin_option (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms) (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (matrix_conjugate : invariant_preservation_under_sigma) (gc : galois_equivariance_prop) :
    rank_bound_inequality ∧ refinement_existence ∧ prop_canonical_bound ∧ m_property ∧ symmetric_sub_algebra_nonempty ∧ def_covering_existence ∧ transcendence_rank_stratification_properties ∧ spectral_dimension_formula ∧ subgroup_lift_for_polynomials :=
  have height_of_evaluation := main_result_part1 G l k bound_iterated graded_alg_hom_iterated matrix_conjugate gc
  have bounded_search_existence := main_result_part2 G l k bound_iterated graded_alg_hom_iterated height_of_evaluation
  have cl := tendsto_pow_zero_of_eps G l k bound_iterated graded_alg_hom_iterated height_of_evaluation bounded_search_existence
  have weighted_matrix_sum := main_result_from_hypotheses_symmetric_algebra_coefficients G l k bound_iterated graded_alg_hom_iterated bounded_search_existence
  ⟨height_of_evaluation, bounded_search_existence, cl, bounded_composition_growth G l graded_alg_hom_iterated cl, main_result_placeholder_symmetric_algebra_coefficients G l bound_iterated good graded_alg_hom_iterated cl, decomposition_via_projection_section l bound_iterated graded_alg_hom_iterated, weighted_matrix_sum,
    main_result_with_class G l bound_iterated good graded_alg_hom_iterated matrix_conjugate gc bounded_search_existence cl weighted_matrix_sum, main_result_simplified G l bound_iterated good graded_alg_hom_iterated gc cl⟩

end theta_series_lie_algebra.C
