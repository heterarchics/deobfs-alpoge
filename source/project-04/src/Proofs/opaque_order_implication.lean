import Proofs.order_energy_inequality
import Proofs.order_sign_sum_bounds
import Proofs.cocycle_pairing_antisymmetry
import Proofs.sorted_list_insertion
import Proofs.derivation_product_identities
import Proofs.cyclic_mod_fin_order
import Proofs.sign_triangle_inequality
import Proofs.sign_homomorphism
import Proofs.involutive_group_presentation
import Proofs.generator_inversion_count
import Proofs.permutation_displacement_sum
import Proofs.order_property_seven
import Proofs.bounded_list_permutation
import Proofs.automorphism_non_torsion_action
import Proofs.twisted_product_covering
import Proofs.cauchy_derivative_holomorphic_lift
import Proofs.log_norm_laplacian_identity
import Proofs.lp2_conjugate_bilinear
import Proofs.antisymmetric_bilinear_bound
import Proofs.bilinear_lp1_bound
import Proofs.contour_integral_decomposition
import Proofs.log_growth_lower_bound
import Proofs.complex_derivative_map
import Proofs.circle_integral_divergence
import Proofs.order_weight_laplacian
import Proofs.order_weight_fiber_bound
import Proofs.smooth_partition_unity
import Proofs.lipschitz_uniform_convergence
import Proofs.l2_norm_eval_bound
import Proofs.lex_sorting_complex
import Proofs.frame_bundle_covering
import Proofs.meromorphic_order_log_transform
import Proofs.pullback_covering_map
import Proofs.covering_map_lift
import Proofs.bounded_covering_map_bounds
import Proofs.nonvanishing_cover_bound
import Proofs.filter_limit_convergence
import Proofs.pullback_discriminant
import Proofs.open_section_order_property
import Proofs.order_iso_discriminant_pullback
import Proofs.local_factorization_order_prop
import Proofs.restricted_cover_factors
import Proofs.weighted_cost_averaging
import Proofs.translated_cocycle_properties
import Proofs.complex_laplacian_continuity
import Proofs.covering_map_path_lift
import Proofs.circle_map_root_decomposition
import Proofs.circle_map_smoothness
import Proofs.fiber_sum_continuity
import Proofs.dense_action_coloring
import Proofs.monodromy_chart_transition

namespace bounded_height_framework.height_bound_conjectures_2.Order

theorem seq_elem : conjunction_bundle_main_implication_framework where
  support_var := complex_sum_inequality_order_weight_and_properties_3
  order_weight_properties := order_prop_1_order_weight_and_properties_3
  order_prop_two := order_prop_2_main_result
  normalForm := vanishing_power_ideal_membership_order_weight_and_properties
  branch := order_main_result
  integral_power_in_subalgebra := main_order_theorem_order_weight_and_properties_2
  order_weight_prop_5 := implies_order_prop_5
  subset_gen_props := subset_generator_properties_instance
  transvection_ext := transvection_extension_main_theorem
  order_weight := main_order_theorem_order_weight_and_properties_3
  induction_on_perms := permutation_induction_result
  order_weight_props_2 := order_prop_7_main_result
  residual := order_vanishing_ideal_to_automorphism_residual
  order_prop_nine_2 := opaque_order_prop_9
  covering_map_from_cocycle_2 := covering_map_from_cocycle_exists
  lifting_order_weight := holomorphic_lifting_property_order_weight_and_properties_2
  cone_height := log_norm_laplacian_identity_order_weight_and_properties_3
  order_weight_prop_4 := holomorphic_lifting_log_norm_order_result
  bil_sum_bound := bounded_bilinear_sum_bound_main
  order_prop_11_weight := order_prop_11_order_weight_and_properties_4
  box_implies_residue_formula := order_prop_12_main_result
  log_growth_lower_bound_2 := log_growth_lower_bound_consequence
  mass := order_prop_13_main_theorem
  circle_integral_vanishing_2 := circle_integral_vanishing_proof
  global_degree_parameter := main_order_theorem_order_weight_and_properties_4
  zero_set_finiteness_2 := fiber_card_bound_and_zero_set_decomposition_statement
  partition := convex_partition_smooth
  box_implies_diff_limit := order_prop_15_main
  finite_dim_eval_bound_2 := finite_dim_eval_bound_holds
  order_weight_props := kernel_existence_with_equivariance_periodicity
  analytic_solution_data := order_prop_16_holds
  log_transform_prop := order_log_transform_property_statement
  order_weight_prop := order_continuous_injective_property_order_weight_and_properties_2
  xi_implies := order_local_trivialization_property_order_weight_and_properties_2
  cm_effective_bound := main_order_prop_two
  dimension_bound_from_chart_and_distortion := order_discriminant_nonvanishing_from_twist_and_dim
  limit := main_theorem_17
  local_boundedness_to_linear_independence_implication := local_boundedness_implication_holds
  lifted_polynomial := main_theorem_order_prop_6
  order_weight_prop_3 := order_prop_seven
  order_weight_prop_2 := main_order_prop_theorem
  shrink := order_prop_nine
  gauge := main_order_proposition_holds
  connection := order_main_theorem_order_weight_and_properties_4
  order_weight_props_3 := order_main_theorem_order_weight_and_properties_3
  exponent_bound_quadratic_form_bounds_2 := order_prop_13_instance
  circle_integral_prop := order_circle_integral_formula
  period := main_theorem_order
  order_prop_15_2 := order_prop_15_main_theorem
  combined_degree_parameter_is := order_prop_16_chain
  order_chain_hyp := opaque_order_main_result

theorem order_simple_implication_theorem : lift_implies_transfer := order_structure_implies_implication seq_elem

end bounded_height_framework.height_bound_conjectures_2.Order
