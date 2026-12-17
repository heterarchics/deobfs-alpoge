import Proofs.scheme_main_implication
import Proofs.residue_map_submodule
import Proofs.scheme_valuation_imp
import Proofs.valuation_stalk_residue_morphism
import Proofs.hensel_lemma_valuation_subring
import Proofs.valuation_radical_ideal_transfer
import Proofs.localization_dvr_property
import Proofs.derivation_kernel_linear_independence
import Proofs.valuation_subring_dvr
import Proofs.perfect_field_embeddings
import Proofs.scheme_height_inequality
import Proofs.dvr_scheme_theory
import Proofs.pushout_automorphism_lift
import Proofs.smooth_implies_reduced
import Proofs.valuation_subring_extension_5
import Proofs.trace_transcendental_bounds
import Proofs.derivation_transcendence
import Proofs.derivation_approximation
import Proofs.scheme_section_construction
import Proofs.number_field_height_extension
import Proofs.valuation_subring_transfer_6
import Proofs.scheme_transcendental_derivative
import Proofs.galois_derivation_invariance
import Proofs.valuation_point_properties
import Proofs.differential_form_integrality
import Proofs.cross_product_scheme
import Proofs.valuation_subring_tensor
import Proofs.derivation_uniqueness

namespace bounded_height_framework.scheme_height_bounds.Scheme

structure uniformly_bounded_params : Prop where
  trans_derivation : transcendental_derivation_structure
  frame_integral_criterion_2 : frame_integral_criterion
  is_galois_extension_galois_ring_of_integers : galois_automorphisms_alg_closure
  frame_membership : frame_membership_condition
  frame_span_basis : frame_span_and_basis_condition
  lie_algebra_derivation : valuation_subring_extension_scheme_theoretic_main
  transcendental_derivative_prop : transcendental_derivative_proportionality
  frame_height_bound_3 : frame_height_bound_existence
  sub_fin_succ : dynamical_system_data
  torsor_construction : chart_data_matrix_quadratic_forms
  frame_transfer_3 : frame_transfer_condition
  zero_length_chain_from_property_result : zero_length_chain_from_property

theorem closure_and_parts (k : scheme_data_bundle) (c : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation) : uniformly_bounded_params :=
  have h_val_div : dvr_residue_field_finite := valuation_subring_dvr
  have derivation_valuation : derivation_valuation_subring_element := scheme_main_implication_scheme_theoretic_main_3 k
  have derivation_nonvanishing : nonzero_derivation_nonvanishing_prime := scheme_implication_theorem k
  have bounded_embeddings : bounded_embeddings_linear_dependence_scheme_theoretic_main_2 := perfect_field_finite_dim
  have norm_degree_bound_2 : norm_degree_bound := scheme_final_consequence k h_val_div
  have h_padic_integrality : padic_integrality := scheme_property_prop_a1 h_val_div norm_degree_bound_2
  have eigenbasis_span : eigenbasis_span_condition := residue_map_fin_fun
  have h_infinite_ideal_approx_2 : valuation_subring_from_radical_ideal := localization_dvr
  have ring_like_struct : ring_like_structure_on_relation := valuation_algebraic_dependence h_val_div h_infinite_ideal_approx_2
  have filtration_data_2 : pullback_context := dvr_generic_point
  have h_affine : affine_open_algebra_construction := scheme_section_main_result k
  have h_algebraic_patch : finite_derivation_data := main_result_166 k h_val_div derivation_valuation derivation_nonvanishing filtration_data_2 h_affine
  have h_chart_matrix : chart_data_matrix_quadratic_forms := main_theorem_namespace_level k h_val_div bounded_embeddings h_algebraic_patch
  have h_smooth_implies_reduced : zero_length_chain_from_property := smooth_reduced_bundle k h_val_div
  have intro_hyp_5 : transcendental_derivation_structure := differential_form_properties k
  have galois_alg_closure : galois_automorphisms_alg_closure := scheme_prop_j_theorem k
  have frame_membership_2 : frame_membership_condition := main_scheme_result c k
  have h_frame_span_basis : frame_span_and_basis_condition := galois_derivation_invariance c galois_alg_closure frame_membership_2
  have subring_transfer : valuation_subring_extension_scheme_theoretic_main := scheme_main_theorem
  have frame_div_bound : frame_divisibility_bound := scheme_main_result_scheme_theoretic_main_3 h_val_div h_infinite_ideal_approx_2 galois_alg_closure subring_transfer
  have frame_transfer : frame_transfer_condition := scheme_prop_o_instance h_val_div h_padic_integrality eigenbasis_span ring_like_struct h_frame_span_basis frame_div_bound
  have integral_bound : frame_integral_bound := scheme_prop_p k
  have h_frame_integral_criterion : frame_integral_criterion := derivation_transcendence c k integral_bound
  have frame_height_bound_2 : frame_height_bound_existence := scheme_main_theorem_proof galois_alg_closure
  have transcendental_deriv_prop : transcendental_derivative_proportionality := scheme_main_result_scheme_theoretic_main_4 k
  have h_indep_bounds : dynamical_system_data := derivation_uniqueness c k
  ⟨intro_hyp_5, h_frame_integral_criterion, galois_alg_closure, frame_membership_2, h_frame_span_basis, subring_transfer, transcendental_deriv_prop,
    frame_height_bound_2, h_indep_bounds, h_chart_matrix, frame_transfer, h_smooth_implies_reduced⟩

theorem done : scheme_data_bundle → reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation → (∀ g, 2 ≤ g → smooth_proper_integral_curve.uniform_height_bound_conjecture_field_extension_valuation g) → main_height_bound_scheme_height_bounds → mordell_weil_main_estimate_scheme_height_bounds_3 :=
  core_conjunction valuation_subring_dvr scheme_main_implication_scheme_theoretic_main_3 scheme_implication_theorem perfect_field_finite_dim scheme_final_consequence scheme_property_prop_a1 residue_map_fin_fun localization_dvr valuation_algebraic_dependence dvr_generic_point
    scheme_section_main_result main_result_166 main_theorem_namespace_level smooth_reduced_bundle differential_form_properties scheme_prop_j_theorem main_scheme_result galois_derivation_invariance scheme_main_theorem scheme_main_result_scheme_theoretic_main_3 scheme_prop_o_instance scheme_prop_p
    derivation_transcendence scheme_main_theorem_proof scheme_main_result_scheme_theoretic_main_4 derivation_uniqueness scheme_main_theorem_implication

end bounded_height_framework.scheme_height_bounds.Scheme
