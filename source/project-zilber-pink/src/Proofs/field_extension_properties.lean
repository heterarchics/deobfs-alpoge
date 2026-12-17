import Proofs.adjoin_semiconjugacy
import Proofs.adjoint_annihilation_bounds
import Proofs.integrality_scaling
import Proofs.cyclotomic_approximation_bounds
import Proofs.kernel_approximation_existence
import Proofs.nilpotent_exp_norm_bound
import Proofs.padic_diophantine_approx
import Proofs.minimal_valuation_exist
import Proofs.galois_normal_closure
import Proofs.galois_discriminant_main
import Proofs.nonarchimedean_ideal_embedding
import Proofs.p_adic_convergence_bounds
import Proofs.valuation_integrality_2
import Proofs.spectral_torsion_integrality
import Proofs.matrix_border_kronecker
import Proofs.ad_valuation_integrality
import Proofs.matrix_congruence_mod
import Proofs.integral_separable_bound
import Proofs.adic_matrix_norm_bounds
import Proofs.separable_minpoly_bounds
import Proofs.adjoint_representation_lie_algebra
import Proofs.nilpotent_kernel_aeval
import Proofs.minpoly_separable_transfer
import Proofs.lattice_map_fixed_points
import Proofs.spectral_weight_eigenvalue
import Proofs.lie_algebra_complex_vector
import Proofs.bilinear_form_preservation
import Proofs.lie_algebra_spectral_decomp
import Proofs.commuting_matrix_nilpotency
import Proofs.spectral_valuation_idempotents
import Proofs.p_adic_exp_approximation
import Proofs.padic_matrix_lifting
import Proofs.spectrum_cardinality_bound
import Proofs.p_adic_logarithm_torsion
import Proofs.ideal_divisor_count_bound
import Proofs.log_power_extension

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
open valuation_integrality_spectral
theorem padic_embedding_into_complex (_ : F.theta_abelian_variety_heights) (_ : F.gram_matrix_determinant) (_ : F.field_descent_valuation) (_ : F.axiom_equivariance) (_ : self_referential_property) (_ : def_integral_approximation_bound) (_ : transfer_structure_congruence.Ab_condition_def) (p : diophantine_valuation_approximation.arith_frob_at_existence) (d : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (r : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n)
    {S : zeta_measure_structure} (x : Ext S) (_ : p_adic_membership_claim S) (_ : eigenspace_decomposition_condition) : bad_reduction_condition S ∧ main_existence_statement_lie_adjugation_intertwining S := by
  have := x.ar.2.2.1
  have := galois_discriminant_main_result; have := B.directional_derivative_via_chart_jacobian_chart_auxiliary; have := B.existence_of_l_adic_element_result; have := valuation_instance_unconditional_frame_derivation_lift; have := matrix_approximation_property_unconditional; have := adic_convergence_implies_target_property; have := main_existence_theorem_valuation_integrality_spectral
  have := centralizer_idempotent_decomposition_result; have := kernel_rank_uniqueness_base_case; have := namespace_exists_valuation_integrality_spectral; have := A.main_existence_statement_holds_unit_approximation_norm_bounds; have := A.submodule_image_existence_holds; have := A.norm_bound_via_real_span; have := A.nilpotent_element_existence_unit_approximation_norm_bounds; have := germ_valuation_axioms.bounded_existence_with_order
  have := germ_valuation_axioms.nonempty_invariant_subspace_claim; have := contraction_like_map.matrix_spectrum_cardinality; have := contraction_like_map.spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2; have := adjoin_generator_property_holds; have := weight_decomposition_proximity.contraction_like_map.auxiliary_result_B; have := weight_decomposition_proximity.contraction_like_map.gcd_in_span_bound; have := E.hensel_lemma_style; have := rational_approximation_mod_p_existence
  have c : E.arc_relation_property → bounded_conjugate_existence := fun c => commutative_derivation_property_main_result c p d r
  have : E.arc_relation_property → p_adic_approximation_property_valuation_integrality_spectral := fun h => structure_equiv_lift.main_conditional_result_lie_algebra_eigenspace namespace_exists_valuation_integrality_spectral (c h) galois_discriminant_main_result B.directional_derivative_via_chart_jacobian_chart_auxiliary
  have : bounded_index_subgroup_existence := by apply bounded_index_subgroup_existence_under_hypothesis <;> with_reducible assumption
  have : refinement_existence := by apply hypotheses_chain_d_implies_full_conclusion <;> with_reducible assumption
  have : adjoin_closure_property := by apply adjoin_closure_implication <;> with_reducible assumption
  have : bounded_denominator_for_algebraic_element := by apply germ_valuation_axioms.auxiliary_implication_spectral_bounds_and_nilpotency <;> with_reducible assumption
  have : bounded_growth_subalgebra := by apply separable_minpoly_eigenbounds.low_range_reflection <;> with_reducible assumption
  have : valuation_integrality_spectral.step_2_commutator_property := by apply germ_valuation_axioms.M_of <;> with_reducible assumption
  have : separable_element_valuation_bound_valuation_integrality_spectral := by apply germ_valuation_axioms.main_result_with_additional_hypothesis <;> with_reducible assumption
  have : kernel_decomposition_property := by apply germ_valuation_axioms.main_result_from_hypothesis_spectral_bounds_and_nilpotency <;> with_reducible assumption
  have : algebraic_structure_statement := by apply germ_valuation_axioms.existence_of_commuting_projection <;> with_reducible assumption
  have : galois_transfer_property := by apply form_preservation_diophantine.finite_generation_implies_galois_transfer <;> with_reducible assumption
  have : conjugation_separation := by apply with_gamma_bound.conjugation_separation_existence <;> with_reducible assumption
  have : Ext S → height_comparison_inequality_valuation_integrality_spectral S := by apply B.main_result_B <;> with_reducible assumption
  have : ext_implies_uniform_bounded_prime_existence S := by apply B.auxiliary_result_B <;> with_reducible assumption
  have : ext_implies_p_adic_membership_gives_bounded_conductor S := by apply B.hypothesis_extension_implies_conclusion <;> with_reducible assumption
  have : prop_d_via_conjunction_transfer S := by apply galois_sum_bound_prop.fixed_point_transfer <;> with_reducible assumption
  have : hypothesis_implies_d S := by apply with_gamma_bound.jet_universe_contains_special_set <;> with_reducible assumption
  have : hypothesis_implies_e S := by apply form_preservation_diophantine.diophantine_property_transfer <;> with_reducible assumption
  have : hypothesis_implies_f S := by apply form_preservation_diophantine.gcd_in_span_bound <;> with_reducible assumption
  have : hypothesis_implies_g S := by apply galois_sum_bound_prop.bound_witness <;> with_reducible assumption
  have : valuation_integrality_spectral.bounded_communicator_or_core_implication S := by apply galois_sum_bound_prop.height_one_real <;> with_reducible assumption
  have : valuation_integrality_spectral.hypothesis_chain_implies_final S := by apply galois_sum_bound_prop.padic_embedding_into_complex <;> with_reducible assumption
  apply min_add_x S <;> with_reducible assumption
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
