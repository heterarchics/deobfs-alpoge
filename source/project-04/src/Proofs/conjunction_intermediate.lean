import Proofs.slice_extension_bound
import Proofs.norm_chart_smoothness
import Proofs.conditional_section_ext
import Proofs.opaque_prop_implication
import Proofs.smooth_cutoff_inverse
import Proofs.cubic_bound_chain_lift
import Proofs.conjugate_cross_product_lift
import Proofs.sup_exp_log_closed_form
import Proofs.decomposition_data_exists
import Proofs.norm_smoothness_analytic
import Proofs.squared_norm_nonneg
import Proofs.complex_linear_decomposition_2
import Proofs.taylor_series_well_defined
import Proofs.chart_section_local
import Proofs.weight_continuity_order
import Proofs.continuity_and_covering
import Proofs.log_norm_smoothness
import Proofs.chart_measure_transfer
import Proofs.decomposition_convergence
import Proofs.smooth_partition_of_unity
import Proofs.cauchy_schwarz_amgm_bounds
import Proofs.cutoff_function_induction
import Proofs.lp_embedding_inner_product
import Proofs.smooth_transition
import Proofs.smooth_ae_extension
import Proofs.lp_norm_bounded_functional
import Proofs.second_deriv_operator_algebra
import Proofs.holomorphic_derivative_vanishing
import Proofs.inner_product_analytic
import Proofs.exp_log_implication_chain
import Proofs.extension_prop_transfer
import Proofs.chart_projection_compatibility
import Proofs.exponential_hessian_inequality
import Proofs.integrability_inequality
import Proofs.smooth_bump_lp2
import Proofs.cont_diff_integrability
import Proofs.namespace_prop_implication_h
import Proofs.directional_derivative

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

theorem seq_elem : conjunction_bundle_main_implication_framework where
  ideal_all_coeffs := coords_instance
  ideal_strict_coeffs := second_derivative_algebra_and_integration
  base_implies_chain_2 := continuity_integrability_and_derivatives
  base_implies_chain := opaque_main_theorem_2
  partition := convex_partition_smooth
  smoothed_step_function := smooth_transition_function
  base_implies_chain_c_2 := base_implies_chain_c_holds
  base_implies_target_2 := base_implies_exponential_hessian_inequality
  base_implies_target := base_implies_target_c
  cut := smooth_cutoff_inverse
  lintegral_level_set_bound := main_theorem_22
  step_matrix_sub := inner_product_analytic_bounds
  density := supremum_exp_log_closed_form
  project := lp_embedding_inner_products
  bounded_linear_rep := main_result_85
  diagonal := decomposition_data_exists_main_implication_framework
  def_witt_subring_supported_away_3 := cauchy_schwarz_and_amgm_bounds
  manifold_implies := chart_section_properties
  manifold_implies_measure := chart_measure_transfer
  cone_bound_implication_2 := hahn_series_derivations
  extended_implies_nonpos := integrability_nonpositive_integral
  decompose := main_theorem_32
  prop_implication_e := norm_properties_and_chart_restrictions
  prop_f_implication := derivative_bundle_alternative_result
  regular := smooth_ae_extension
  equivariant_adjoint_subring := nested_prop_implication_h
  analytic_continuation_imaginary_axis := chart_section_projection
  gaussian_weighted_cutoff := main_result_prop_implication_j
  prop_k_implication := prop_implication_k_holds
  prop_implication_11 := prop_implication_l_holds
  main_implication := extended_prop_implies_decomposition_convergence
  limit := main_theorem_17
  prop_implication_o := opaque_prop_implication_o
  conjunction_2 := conditional_extension_of_sections
  extension_prop_2 := extension_prop_theorem
  extension := main_multi_implication_prop_result
  bump_function_estimate_result := triple_implication_prop_holds

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
