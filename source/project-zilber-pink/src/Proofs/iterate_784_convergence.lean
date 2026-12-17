import Proofs.master_hypotheses_bundle_2
import Proofs.iterated_growth_bounds
import Proofs.det_bound_growth_iterate
import Proofs.property_transfer_iterate

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.master_hypotheses_bundle_derived_properties
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
variable (o : pair_nb_condition)
include o
theorem w_is_grade_zero (F : ℕ → ℕ) (g : fast_growing_structure F) : X.self_referential_bounded_existence_a (iterate_99^[784] F) ∧ X.ackermann_growth_bounds_3 (iterate_99^[784] F) ∧ X.sum_decay_bound (iterate_99^[784] F) :=
  ⟨chart_existence_from_domain_regular g (@decomposition_property_theorem (scaled_matrix g) o), rational_num_bound g (@derived_prop_metric_dominations (scaled_matrix g) o), computable_list_tail g (@sum_bound_property_holds (scaled_matrix g) o)⟩
theorem bounded_existence_on_784_iterate (F : ℕ → ℕ) (g : fast_growing_structure F) : approximation_valuation_bounds.bounded_existence_property_approximation_valuation_bounds_2 (iterate_99^[784] F) := iterate_growth_properties.iterate_784_property_a g (@opaque_prop_master_hypotheses_bundle_derived_properties_6 (scaled_matrix g) o)
theorem indexed_setoid_lookup (F : ℕ → ℕ) (g : fast_growing_structure F) : approximation_valuation_bounds.bounded_existence_property_n (iterate_99^[784] F) := iterate_growth_properties.iterate_784_property_b g (@conjecture_vanishing_exponent_56_top_master_hypotheses_bundle_derived_properties (scaled_matrix g) o)
theorem main_disjunction_on_784_iterate (F : ℕ → ℕ) (g : fast_growing_structure F) (e : basis_existence_decomposition.coefficient_data_from_nonempty F) : irreducible_triple_structure.main_disjunction_or_reduction (iterate_99^[784] F) :=
  iterate_growth_properties.iterate_784_growth_bound g (@opaque_prop_master_hypotheses_bundle_derived_properties_8 (scaled_matrix g) o) (@vanishing_exponent_56_conjecture (scaled_matrix g) o) (@main_hypothesis_104_master_hypotheses_bundle_derived_properties (scaled_matrix g) o) e
theorem shifted_set (bounded_of_succ : smoothness_elimination_density.generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (standard_derivative_on_ratfunc : smoothness_elimination_density.derivations_extend_to_transcendence_basis) (swap_flag : smoothness_elimination_density.jacobian_determinant_bound_smoothness_elimination_density) (b_jacobi_identity : smoothness_elimination_density.transfer_data_property) (tb : W.zero_set_measure_bound) (matrix_map_subtype : smoothness_elimination_density.function_growth_property) (property_B_monotone_in_R : smoothness_elimination_density.dense_nondegenerate_coefficients_smoothness_elimination_density_2) (S : zeta_measure_structure) (span_inclusion : matrix_determinant_diophantine_approximation.theta_condition S)
    (submonoid_element_is_nonsingular : W.cross_domain_galois_bound S) (F : ℕ → ℕ) (g : fast_growing_structure F) : X.exists_bounded_solution_with_divisibility (iterate_99^[784] F) S := fun D n R c a b => by
  letI := scaled_matrix g
  exact (large_conjunction_implication o.domain_topology (domain_regularization_coefficient_decomposition o) span_inclusion submonoid_element_is_nonsingular o.base_exists (opaque_prop_master_hypotheses_bundle_derived_properties_7 o) bounded_of_succ standard_derivative_on_ratfunc swap_flag b_jacobi_identity tb matrix_map_subtype property_B_monotone_in_R (opaque_prop_master_hypotheses_bundle_derived_properties_8 o) (vanishing_exponent_56_conjecture o) (main_hypothesis_104_master_hypotheses_bundle_derived_properties o)
    (nonvanishing_evaluation_lattice_property o) (diophantine_approximation_exponent_48 o) (lattice_projection_multiplicative_property o) D n R c a b).imp fun _ h => ⟨h.1.trans (lower_bound_iterate g (by decide) R), h.2⟩
end fast_growing_bounds_algebraic.master_hypotheses_bundle_derived_properties
