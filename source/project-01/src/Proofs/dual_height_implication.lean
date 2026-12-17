module
public import Proofs.prime_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual

structure dual_structure_bundle : Prop where
  dual_wronskian_transfer_dual_height_bound_instances : Dual.dual_wronskian_transfer_dual_space_heights_3
  dual_frame_determinant_characterization_dual_height_bound_instances : Dual.dual_kaehler_jacobian_transcendence
  dual_product_form_multiplicativity_dual_height_bound_instances : Dual.dual_kaehler_differential_transfer
  dual_valuation_extension_dual_height_bound_instances : Dual.valuation_extension_algebraic
  dual_simultaneous_valuation_extension_dual_height_bound_instances : Dual.dual_valuation_subring_extension
  dual_frame_valuation_extension_dual_height_bound_instances : Dual.gauss_norm_2
  dual_valuation_axioms_dual_height_bound_instances : Dual.dual_valuation_prime_power_structure
  dual_extension_multivariate_theorem : Dual.valuation_algebra_compat
  dual_extension_simple_theorem : Dual.dual_extension_simple
  dual_independence_transfer_theorem : Dual.derivation_unit_ball
  dual_independence_from_valuation_theorem : Dual.dual_derivations_frobenius
  dual_independence_refinement_theorem : Dual.valuation_residue_field
  dual_separated_generates_element_theorem : Dual.separation_and_approximation
  dual_prop_1 : Dual.dual_differential_bound
  dual_prop_2 : Dual.dual_approximation
  digits : Dual.dense_data_structure
  dual_prop_4 : Dual.residue_field_derivations
  dual_prop_5 : Dual.pth_power_valuation
  lift : Dual.Lift
  dual_prop_6 : Dual.dual_valuation_properties
  dual_prop_7 : Dual.dual_monotonicity
  dual_prop_8 : Dual.dual_product_monotonicity
  dual_prop_9 : Dual.valuation_subring_residue_2
  dual_prop_10 : Dual.dual_product_inequality
  dual_prop_11 : Dual.isometry_and_asymptotics
  dual_prop_12 : Dual.dual_full_specialization
  dual_prop_13 : Dual.theta_image_subgroup
  dual_prop_14 : Dual.dual_pair_product_map_2
  dual_prop_15 : Dual.inverse_subring
  dual_cocycle_existence_theorem : Dual.dual_map_injectivity
  commutator : Dual.dual_map_restrictions
  dual_height_monotonicity_statement : Dual.valuation_implication_chain
  dual_module_height_product_formula_statement : Dual.germ_adjoin_finite_dim
  dual_height_field_extension_scaling_statement : Dual.dual_field_extension
  dual_product_independence_statement : Dual.algebraic_linear_independence
  dual_height_product_identity_statement : Dual.linear_disjointness_fubini
  dual_ring_homomorphism_compatibility_statement : Dual.dual_field_transfer
  dual_algebra_extension_and_product_statement : Dual.dual_map_properties
  dual_number_field_splitting_statement : Dual.dual_valuation_bounds
  error_term_basic_properties : Dual.dual_subfield_closure
  dual_valuation_existence_dual_height_bound_instances : Dual.valuation_extension_kahler_2
  dual_valuation_lifting_dual_height_bound_instances : Dual.dual_valuation_lifting_dual_space_heights
  dual_ideal_coefficient_bound_dual_height_bound_instances : Dual.dual_transcendence_basis_discriminant
  dual_height_one_spectrum_finiteness_dual_height_bound_instances : Dual.dual_finite_dimensional_adjoin
  dual_power_valuation_bound_dual_height_bound_instances : Dual.dual_valuation_height_one_kaehler
  dual_height_lower_bound_dual_height_bound_instances : Dual.fractional_ideal_valuations
  dual_height_upper_bound_dual_height_bound_instances : Dual.valuation_bounds
  compare : Dual.dual_height_comparison
  dual_vanishing_implies_minimality_instance : Dual.adjoin_map_transfer
  algebraic_closure_uniqueness_instance : Dual.algebraic_closure_uniqueness
  theta_analytic_properties_instance : Dual.theta_analytic_properties
  product_admissibility_scheme_instance : Dual.product_admissibility_scheme
  torsion_existence_scheme_instance : Dual.torsion_existence_scheme
  build_monic_poly : Dual.good_hypothesis
  dual_uniqueness_and_galois_instance : Dual.dual_uniqueness_and_galois
  dual_algebraic_shift_closure_property : Dual.dual_algebraic_shift_closure
  linear_combination_sym : Dual.theta_series_modular
  dual_theta_existence_property : Dual.dual_theta_torsion
  dual_theta_nonvanishing_property : Dual.theta_additive_lift
  dual_theta_fixed_point_automorphism_property : Dual.nsmul_surjective_kernel_card
  dual_theta_galois_characterization_property : Dual.dual_theta_injectivity
  dual_theta_lattice_decomposition_property : Dual.dual_rational_subgroup
  dual_number_field_ring_homomorphism_property : Dual.dual_scheme_noetherian_countable
  dual_property_3 : Dual.dual_linear_independence_preservation
  dual_property_4 : Dual.star_analytic_gauge_data_2
  dual_property_5 : Dual.congruence_symmetry
  dual_property_6 : Dual.polynomial_ideal_vanishing
  dual_property_7 : Dual.modular_form_qexp
  dual_property_8 : Dual.dual_preserved_under_algebra_map
  dual_property_9 : Dual.dual_pairing_specialization
  dual_property_10 : Dual.witt_vector_poly_eval
  small : Dual.choice_admissibility

def dual_height_bound_existence_valuation_independence_main_theorems : Prop := ∃ R C, dual_height_bound_statement_dual_space_heights R C

def implication_chain_with_free_ring : Prop :=
  dual_structure_bundle → pi_measure_box → independence_valuation_transfer → symmetric_valuation_condition → FreeRing → valuation_uniqueness_valuation_independence_main_theorems → polynomial_evaluation_injectivity → residue_map_valuation_subring
def implication_chain_with_contraction : Prop :=
  dual_structure_bundle → pi_measure_box → symmetric_valuation_condition → valuation_uniqueness_valuation_independence_main_theorems → automorphism_extension_with_point_shift → wronskian_transcendence_independence → is_universal_admissible
def implication_chain_with_embedding : Prop :=
  dual_structure_bundle → embedding_structure_sieve_bilinear_intersection_axioms → injective_map_has_periodic_point → spec_stalk_naturality → iterated_avoidance_with_valuation
def implication_chain_with_localization : Prop :=
  dual_structure_bundle → integral_element_valuation_bounds → localization_away_quotient_monomial → polynomial_evaluation_injectivity
def elementary_row_addition : Prop :=
  dual_structure_bundle → pi_measure_box → localization_away_quotient_monomial → symmetric_valuation_condition → FreeRing → valuation_uniqueness_valuation_independence_main_theorems → valuation_existence_valuation_independence_main_theorems → residue_map_and_algebraic_transfer → automorphism_extension_with_point_shift → valuation_pullback_relations
def implication_chain_to_bound_via_embeddings : Prop :=
  dual_structure_bundle → pi_measure_box → embedding_structure_sieve_bilinear_intersection_axioms → field_extension_with_embeddings → prop_congruence_to_bound
def implication_from_dual_structure_to_subfield_valuation : Prop :=
  dual_structure_bundle → valuation_approximation_and_span
def implication_chain_to_independence_valuation_equivalence : Prop :=
  dual_structure_bundle → integral_element_valuation_bounds → independence_valuation_transfer → symmetric_valuation_condition → FreeRing → independence_valuation_equivalence
def implication_from_correlation_to_valuation_triangle : Prop :=
  dual_structure_bundle → independence_valuation_equivalence → determinant_valuation_transfer
def implication_from_correlation_to_determinant_valuation : Prop :=
  dual_structure_bundle → valuation_approximation_and_span → valuation_of_determinant_is_power
def implication_from_correlation_to_independence_preservation : Prop :=
  dual_structure_bundle → adjoin_linear_independence_valuation → independence_valuation_transfer
def implication_from_correlation_to_separable_independence : Prop :=
  dual_structure_bundle → adjoin_linear_independence_valuation
def correlation_vanishing_implies_valuation_ring_existence_valuation_independence_main_theorems_3 : Prop :=
  dual_structure_bundle → spec_stalk_naturality
def correlation_vanishing_implies_dim_wise_ideal_bound : Prop :=
  dual_structure_bundle → iterated_avoidance_with_valuation → automorphism_valuation_fixed_point → extends_concentration_data → prop_height_bound_alternative → maximal_prime_divisibility → prop_dim_wise_ideal_bound
def correlation_vanishing_implies_convex_comb_tag : Prop :=
  dual_structure_bundle → embedding_structure_sieve_bilinear_intersection_axioms → is_convex_comb_tag
def implication_to_shifted_determinant_invariance : Prop :=
  dual_structure_bundle → pi_measure_box → automorphism_extension_with_point_shift → quotient_map_properties
def correlation_vanishing_implies_nonzero_coefficient : Prop :=
  dual_structure_bundle → prop_height_bound_alternative → integrality_criterion_valuation
def correlation_vanishing_implies_valuation_set_maximal_element : Prop :=
  dual_structure_bundle → pi_measure_box → automorphism_extension_with_point_shift → determinant_valuation_transfer → valuation_approximation_and_span → simultaneous_valuation_approximation_valuation_independence_main_theorems → valuation_of_determinant_is_power → valuation_set_with_maximal_element
def correlation_vanishing_implies_valuation_division_property : Prop :=
  dual_structure_bundle → integral_element_valuation_bounds
def correlation_vanishing_implies_valuation_existence : Prop :=
  dual_structure_bundle → independence_valuation_transfer → valuation_existence_valuation_independence_main_theorems
def prop_hyp_a_concl_free_ring_valuation_independence_main_theorems_3 : Prop :=
  dual_structure_bundle → integral_element_valuation_bounds → symmetric_valuation_condition → FreeRing
def correlation_to_valuation_uniqueness_implication : Prop :=
  dual_structure_bundle → FreeRing → valuation_uniqueness_valuation_independence_main_theorems
def correlation_to_symmetric_valuation_implication : Prop :=
  dual_structure_bundle → adjoin_linear_independence_valuation → symmetric_valuation_condition
def multi_hypothesis_to_valuation_composition_implication : Prop :=
  dual_structure_bundle → independence_valuation_transfer → symmetric_valuation_condition → FreeRing → residue_map_and_algebraic_transfer
def thirteen_hypothesis_chain_proposition : Prop :=
  dual_structure_bundle → pi_measure_box → localization_away_quotient_monomial → symmetric_valuation_condition → FreeRing → valuation_existence_valuation_independence_main_theorems → determinant_valuation_transfer → automorphism_extension_with_point_shift → valuation_set_with_maximal_element →
  residue_map_valuation_subring → valuation_pullback_relations → is_universal_admissible → maximal_prime_divisibility
def single_implication_to_approximation_property : Prop :=
  dual_structure_bundle → valuation_approximation_property_valuation_independence_main_theorems
def triple_implication_to_automorphism_fixed_point : Prop :=
  dual_structure_bundle → valuation_approximation_property_valuation_independence_main_theorems → finite_valuation_extensions → automorphism_valuation_fixed_point
def single_implication_to_embedding_structure : Prop :=
  dual_structure_bundle → embedding_structure_sieve_bilinear_intersection_axioms
def five_hypothesis_chain_to_galois_point : Prop :=
  dual_structure_bundle → pi_measure_box → embedding_structure_sieve_bilinear_intersection_axioms → adjoin_linear_independence_valuation → prop_bound_to_galois_point
def single_implication_a_to_b : Prop :=
  dual_structure_bundle → block_matrix_property_preserved
def triple_implication_a_to_d : Prop :=
  dual_structure_bundle → block_matrix_property_preserved → pi_measure_box → field_extension_with_embeddings
def seven_hypotheses_chain : Prop :=
  dual_structure_bundle → is_convex_comb_tag → prop_congruence_to_bound → prop_bound_to_galois_point → quotient_map_properties → dual_height_bound_existence_valuation_independence_main_theorems → extends_concentration_data
def single_implication_a_to_d_alt : Prop :=
  dual_structure_bundle → prop_height_bound_alternative
def single_implication_a_to_e : Prop :=
  dual_structure_bundle → prop_ideal_height_to_bound
def single_implication_a_to_f : Prop :=
  dual_structure_bundle → prop_bound_to_height_condition
def triple_implication_a_to_v : Prop :=
  dual_structure_bundle → adjoin_linear_independence_valuation → pi_measure_box → automorphism_extension_with_point_shift
def discriminant_prime_bound : Prop :=
  dual_structure_bundle → discriminant_real_arithmetic
def triple_implication_chain_a : Prop :=
  dual_structure_bundle → valuation_approximation_and_span → discriminant_real_arithmetic → simultaneous_valuation_approximation_valuation_independence_main_theorems
def double_implication_chain_a : Prop :=
  dual_structure_bundle → adjoin_linear_independence_valuation → pi_measure_box
def triple_implication_chain_e : Prop :=
  dual_structure_bundle → integral_element_valuation_bounds → localization_away_quotient_monomial
def correlation_implies_contraction_convergence : Prop :=
  dual_structure_bundle → wronskian_transcendence_independence
def correlation_implies_finite_valuation_extensions : Prop :=
  dual_structure_bundle → finite_valuation_extensions
def correlation_implies_periodic_point : Prop :=
  dual_structure_bundle → injective_map_has_periodic_point
def valuation_subring_preservation : Prop := dual_structure_bundle → prop_dim_wise_ideal_bound → integrality_criterion_valuation → prop_ideal_height_to_bound → prop_bound_to_height_condition → global_congruence_property

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
