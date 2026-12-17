import Proofs.inductive_fiber_predicates

set_option autoImplicit false
namespace diophantine_height_bound
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure matrix_quadratic_form_bounds.F
def dim_preservation_property (k : ℕ) : Prop := base_property_quantifier k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, compatible_tau_lie l x →
  is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) ∧ dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) = product_height l x
structure symplectic_structure (k : ℕ) : Prop where
  (lb : good_structure_bundle k) (mod : property_existence_and_separation k) (weighted_matrix_sum : rank_comparison_and_fiber_condition k) (cl : def_zariski_dense_subset k) (property_from_lower_bound : lie_algebra_zariski_closure k) (alg : property_dimension_bound k) (brumerkraemer_bound : dim_preservation_property k) (orbit_triviality : countable_cover_property k) (as : property_growth_bound k)
  (iterated_99_composition : analytic_extension_criterion k) (mod_witness : fiberwise_zariski_density_condition k) (section_property : ∀ S, algebraic_point_property k S) (spec : ∀ S, def_spec_with_algebraic_point k S) (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion k) (weight_ker_subgroup : gamma_function_space_inclusion k) (auxiliary_result_J : property_cardinality_bound k) (jet_universe_contains_special_set : property_spread k)
structure descent_data_centralizer_adjoin_approximation (k : ℕ) : Prop extends symplectic_structure k where
  (rel : product_zariski_membership k) (lattice_relation_uniqueness : main_approximation_claim k)
def lie_ideal_chart_cover_axioms_bundle (k : ℕ) (S : zeta_measure_structure) : Prop := ∀ g, good_triples_height.holds_for_all_matrices k g fun M => ∀ a : separating_model_data g M, Nonempty (pair_nb_condition S a)
theorem scaled_cardinality {k g M : ℕ} (l : good_triples_height.OpSubgroupStructure k g M) : 3 ∣ M :=
  l.relation_energy_divides_M (by norm_num) (approximation_growth_bounds.le_R_implies_le_E k (by omega))
end diophantine_height_bound
