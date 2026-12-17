import Proofs.valuation_extension_uniqueness
import Proofs.frobenius_fixed_congruence
import Proofs.ring_hom_lifting_galois
import Proofs.etale_integral_closure_finite
import Proofs.tale_etale_criterion
import Proofs.implicit_function_etale
import Proofs.galois_fixed_field_etale
import Proofs.matrix_modular_reduction
import Proofs.matrix_reduction_mod
import Proofs.projection_annihilator
import Proofs.derivation_stable_subrings
import Proofs.valuation_subring_properties_5
import Proofs.etale_extension_existence
import Proofs.ring_hom_extension_lifting
import Proofs.valuation_ring_gluing
import Proofs.ring_cover_gluing
import Proofs.residue_compatible_subring
import Proofs.relation_transfer_fiber
import Proofs.p_power_etale_existence
import Proofs.galois_equivariant_subring
import Proofs.valuation_residue_structure
import Proofs.valuation_extension_uniqueness_2
import Proofs.tale_etale_compatibility
import Proofs.eigenvalue_bilinear_negation
import Proofs.compatible_embedding_lifting
import Proofs.integral_extension_assembly
import Proofs.etale_classification
import Proofs.valuation_transfer_character
import Proofs.unit_eval_embedding_specialization
import Proofs.zeta_theta_subring
import Proofs.eigenvalue_projection
import Proofs.integral_extension_automorphism
import Proofs.etale_finite_localization
import Proofs.etale_subring_valuation
import Proofs.derivation_matrix_leibniz
import Proofs.homogeneous_element_properties

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.integral_extension_automorphism

theorem main_result_under_hypotheses_integral_extension_automorphism (fn : homomorphism_compatibility) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (p_adic_norm_formula : H.m_def_14) (coefficient_true_branch : galois_analytic_division_framework.morphism_transfer_property) (vb : evaluation_subspace.lift_to_module_element) (ex : complex_matrix_G.valuation_ring_sigma_existence_approximate_eigen_valuation) (inj : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius) (implies_prop_c_from : measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence)
    (to_witness : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (star : measurable_bounded_measurable_bounded_integrability.equivariance_valuation_approximation) (commutator_x : measurable_bounded_measurable_bounded_integrability.main_conjunction_property_power_series_valuation_galois) (amf_construction : measurable_bounded_measurable_bounded_integrability.m_def_4) (approx_norm : derivations_valuations_frobenius.cross_sum_definition) (five_hypotheses_imply_coprime_valuation_property : valuation_frobenius_approximation.coprime_valuation_property) (A_factorial_bound : valuation_frobenius_approximation.galois_symmetry) (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization)
    (valuation_integral_condition_unconditional : galois_analytic_division_framework.valuation_integral_condition) (S : zeta_measure_structure) (all : matrix_degree_bounded.is_valid_section S) : valuation_lifting.main_statement S := by
  have := R.shift_deriv; have := R.etale_eval2_hom_property; have := R.pushout_derivation_lifting; have := R.exists_compl_x; have := R.swap_sum_components; have := R.push; have := R.lift_concat; have := R.lift_zeros_mod_nilpotent
  have := R.block_to_move_alt; have := R.cover_family_is_cover; have := R.frobenius_fixed_point_congruence; have := R.R_2 ex; have := structure_block_decomposition.c_vertex_element; have := integral_closure_etale.etale_factorization_through_integrally_closed_subring; have := tale_etale_finite_criterion.tale_finite_criterion_placeholder; have := implicit_function_etale.compose_bounded_search_witness
  have := evaluation_subspace.P.exp_nilpotent_mem_group; have := evaluation_subspace.P.transfer_property_intertwiner_conjugation; have := evaluation_subspace.P.int; have := diophantine_approximation_property_holds_integral_extension_automorphism; have monomial_to_poly := co_exp_ad_eq_xi fn; have := scaled_y0
  have : subring_containment_property := tag_of (gcd_in_span_bound ‹_› ‹_›) ‹_› ‹_›
  have : ring_closure_property := by apply final_height_dichotomy.at_4; assumption
  have : galois_action_on_lattices := by apply final_height_dichotomy.commute_conjugate_swap <;> assumption
  have : valuation_nonvanishing_property := by apply derivation_integral_extension.valuation_nonvanishing_property_from_lifting <;> assumption
  have : main_existence_property_integral_extension_automorphism_2 := by apply Box_g6_eval.main_existence_property_ring_hom_extension_gluing <;> assumption
  have : specialized_data_property := by apply Box_g6_eval.perfect_closure_implies_specialized_data_property <;> assumption
  have : pushout_property := by apply Box_g6_eval.box_sum_over_finite_set <;> assumption
  have : global_solution_property := by apply Box_g6_eval.main_consequence_ring_hom_extension_gluing <;> assumption
  have : isomorphism_extension_property_integral_extension_automorphism := by apply etale_lifting.is_adic_complete_of_two_conditions <;> assumption
  have : uniqueness_compatibility_property := by apply etale_lifting.extend_by_default <;> assumption
  have : localization_property := by apply etale_lifting.theta_image_set <;> assumption
  exact height_bind_le S (zeta_theta_valuation_subring.d_dx2 implies_prop_c_from to_witness star commutator_x amf_construction approx_norm five_hypotheses_imply_coprime_valuation_property A_factorial_bound nat_literal_bound (identity_lift_in_equivalence_class poly_size_bound) span_of_pair.from_a span_of_pair.a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J_t_eq_one span_of_pair.a_le_t_minus_invR_times_J monomial_to_poly p_adic_norm_formula coefficient_true_branch) span_of_pair.a_le_t_minus_invR_times_J_general (evaluation_subspace.etale_subring_valuation.ackermann_bound_by_A vb evaluation_subspace.ring_homomorphism_height_transfer_frame_derivation_lift) valuation_integral_condition_unconditional S all)
    (by apply final_height_dichotomy.neighborhood_property_conclusion <;> assumption) (by apply eigenvalue_bound_set.main_result_step_two <;> assumption) (by apply eigenvalue_bound_set.embed_inr_to_complex <;> assumption) (by apply eigenvalue_bound_set.abs_le_one_cases <;> assumption)
    (by apply adic_lifting_conditions.main_result_step_three <;> assumption) (by apply etale_lifting.linear_bound_coefficient <;> assumption) (by apply derivation_integral_extension.main_result_final <;> assumption) (by apply eigenvalue_bound_set.main_classification_result <;> assumption)
    (by apply derivation_transfer_character_space.secondary_classification_result <;> assumption) (by apply adic_lifting_conditions.combined_symplectic_specialization_result <;> assumption) inj

end almost_complex_lattice_automorphic.integral_extension_automorphism
