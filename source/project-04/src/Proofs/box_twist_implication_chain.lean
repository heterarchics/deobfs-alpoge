import Proofs.monodromy_covering_lift

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open Order adelic_structure

def implication_box_twist_to_admissible : Prop := entropy_admissibility → admissible_axioms

def implication_box_twist_to_periodic_integral : Prop := entropy_admissibility → order_smooth_measure_bound_property → order_path_integral_bound_property → periodic_integral_bound

def implication_box_twist_to_asymptotic_sum : Prop := entropy_admissibility → order_smooth_measure_bound_property → order_circle_integral_formula_property → periodic_integral_bound → asymptotic_sum_bound_monodromy_covering_lifts

def implication_chain_to_sum_magnitude_bound : Prop := entropy_admissibility → order_one_dim_cover_property → subadditive_monotone_functional → order_log_measure_existence_property → order_smooth_measure_bound_property → sum_of_masses_bound → asymptotic_sum_bound_monodromy_covering_lifts → sum_magnitude_bound

def implication_prop_5_monodromy_covering_lifts : Prop := entropy_admissibility → order_finite_vanishing_property → nonzero_element_with_property → sum_magnitude_bound → covering_space_index_bound

def implication_prop_6 : Prop := entropy_admissibility → height_conjectures_and_cross_ratio → order_discriminant_nonvanishing_property → Order.finite_places_bijection → dual_subfield_closure → coherent_sheaf_section_nonvanishing

def implication_prop_7 : Prop := entropy_admissibility → order_local_trivialization_property_order_weight_and_properties_3 → good_hypothesis → dual_subfield_closure → admissible_axioms → covering_space_index_bound → coherent_sheaf_section_nonvanishing → nevanlinna_main_theorem

def prop_implication_a_monodromy_covering_lifts : Prop := entropy_admissibility → admissible_axioms → order_triviality_main

def prop_implication_b_monodromy_covering_lifts : Prop := covering_map_from_cocycle → local_lift_punctured_disk → continuous_lift_convex_open

def prop_implication_c_monodromy_covering_lifts : Prop := continuous_lift_convex_open → homotopy_endpoint_continuity → lift_multidisk_convex

def prop_implication_d_monodromy_covering_lifts : Prop := entropy_admissibility → admissible_axioms → monomial_order_formula

def prop_implication_e_monodromy_covering_lifts : Prop := entropy_admissibility → admissible_axioms → tube_covering_factorization

def implication_multidisk_lift_to_local_conjugacy : Prop := lift_multidisk_convex → monomial_order_formula → local_conjugacy_near_point

def implication_covering_tower_to_divisor_property : Prop := dual_subfield_closure → monomial_order_formula → tube_covering_factorization → local_conjugacy_near_point → tube_covering_divisor_property

def implication_box_twist_to_kappa_lambda_property : Prop := entropy_admissibility → pullback_covering_property → main_pointwise_bound_discriminant_height_main_2 → dual_subfield_closure → lift_multidisk_convex → monomial_order_formula → tube_covering_kappa_Lambda_property

structure conjunction_bundle_main_implication_framework : Prop where
  error_term_basic_properties : dual_subfield_closure
  admissible_axioms_2 : implication_box_twist_to_admissible
  implication_box_twist : implication_box_twist_to_periodic_integral
  box_twist_asymptotic : implication_box_twist_to_asymptotic_sum
  h_sum_magnitude_bound : implication_chain_to_sum_magnitude_bound
  monodromy_covering_lifts_2 : implication_prop_5_monodromy_covering_lifts
  h_implication_prop_6 : implication_prop_6
  implication_prop_7_2 : implication_prop_7
  monodromy_lifts_2 : prop_implication_a_monodromy_covering_lifts
  local_lift_punctured_disk_2 : local_lift_punctured_disk
  continuous_lift_convex : prop_implication_b_monodromy_covering_lifts
  homotopy_endpoint_cont : homotopy_endpoint_continuity
  monodromy_covering_lifts : prop_implication_c_monodromy_covering_lifts
  h_monodromy_lift : prop_implication_d_monodromy_covering_lifts
  monodromy_lifts : prop_implication_e_monodromy_covering_lifts
  multidisk_to_conjugacy : implication_multidisk_lift_to_local_conjugacy
  tower_to_divisor : implication_covering_tower_to_divisor_property
  implication_box_twist_kappa_lambda : implication_box_twist_to_kappa_lambda_property

structure reduced_conjunction_bundle : Prop where
  level : dual_subfield_closure
  restrict_analytic_to_real_segment : admissible_axioms
  bound : nevanlinna_main_theorem
  order_triviality : order_triviality_main
  over_set_definition : tube_covering_divisor_property
  norm_bound_term : tube_covering_kappa_Lambda_property
  continuous_lift_convex_open_2 : continuous_lift_convex_open
  family : homotopy_endpoint_continuity

theorem bundle_to_reduced (f_is_additive : entropy_admissibility) (o : Order.conjunction_bundle_main_implication_framework) (pullback_covering_prop : pullback_covering_property) (pointwise_bound_discriminant : main_pointwise_bound_discriminant_height_main_2)
    (h : conjunction_bundle_main_implication_framework) : reduced_conjunction_bundle := by
  have covering_map_from_cocycle_2 : Order.covering_map_from_cocycle := o.covering_map_from_cocycle_2
  have lifting_order_weight : Order.holomorphic_lifting_property_order_weight_and_properties_3 := o.lifting_order_weight
  have cone_height : Order.log_norm_laplacian_identity_order_weight_and_properties_2 := o.cone_height
  have order_weight_prop_4 : Order.order_condition_log_sum := o.order_weight_prop_4 lifting_order_weight cone_height
  have bil_sum_bound : Order.bounded_bilinear_sum_bound := o.bil_sum_bound
  have order_prop_11_weight : Order.order_condition_full := o.order_prop_11_weight order_weight_prop_4 bil_sum_bound
  have box_implies_residue_formula : Order.residue_integral_formula := o.box_implies_residue_formula f_is_additive
  have log_growth_lower_bound_2 : Order.log_growth_lower_bound := o.log_growth_lower_bound_2
  have mass : Order.weight_sum_upper_bound := o.mass box_implies_residue_formula log_growth_lower_bound_2
  have circle_integral_vanishing_2 : Order.circle_integral_vanishing := o.circle_integral_vanishing_2
  have global_degree_parameter : Order.sum_of_masses_bound := o.global_degree_parameter box_implies_residue_formula mass circle_integral_vanishing_2
  have zero_set_finiteness_2 : Order.zero_set_finiteness := o.zero_set_finiteness_2
  have partition : Order.smooth_partition_of_unity_order_weight_and_properties_2 := o.partition
  have box_implies_diff_limit : Order.differentiable_limit_theorem := o.box_implies_diff_limit f_is_additive
  have finite_dim_eval_bound_2 : Order.finite_dim_eval_bound := o.finite_dim_eval_bound_2
  have xi_implies : Order.order_local_trivialization_property_order_weight_and_properties_3 := o.xi_implies f_is_additive
  have cm_effective_bound : Order.height_conjectures_and_cross_ratio := o.cm_effective_bound f_is_additive
  have dimension_bound_from_chart_and_distortion : Order.order_discriminant_nonvanishing_property := o.dimension_bound_from_chart_and_distortion f_is_additive finite_dim_eval_bound_2
  have limit : Order.finite_places_bijection := o.limit f_is_additive xi_implies box_implies_diff_limit
  have lifted_polynomial : Order.good_hypothesis := o.lifted_polynomial f_is_additive xi_implies
  have order_weight_prop_3 : Order.order_one_dim_cover_property := o.order_weight_prop_3 f_is_additive xi_implies
  have order_weight_prop_2 : Order.order_finite_vanishing_property := o.order_weight_prop_2 f_is_additive order_weight_prop_3 lifting_order_weight zero_set_finiteness_2
  have shrink : Order.nonzero_element_with_property := o.shrink f_is_additive
  have gauge : Order.subadditive_monotone_functional := o.gauge f_is_additive order_weight_prop_3 order_prop_11_weight partition
  have connection : Order.order_log_measure_existence_property := o.connection order_weight_prop_3 order_prop_11_weight
  have order_weight_props_3 : Order.order_smooth_measure_bound_property := o.order_weight_props_3 f_is_additive order_weight_prop_3
  have exponent_bound_quadratic_form_bounds_2 : Order.order_path_integral_bound_property := o.exponent_bound_quadratic_form_bounds_2 f_is_additive order_weight_prop_3 order_weight_props_3
  have circle_integral_prop : Order.order_circle_integral_formula_property := o.circle_integral_prop
  have error_term_basic_properties : dual_subfield_closure := h.error_term_basic_properties
  have admissible_axioms_2 : admissible_axioms := h.admissible_axioms_2 f_is_additive
  have implication_box_twist : periodic_integral_bound := h.implication_box_twist f_is_additive order_weight_props_3 exponent_bound_quadratic_form_bounds_2
  have box_twist_asymptotic : asymptotic_sum_bound_monodromy_covering_lifts := h.box_twist_asymptotic f_is_additive order_weight_props_3 circle_integral_prop implication_box_twist
  have h_sum_magnitude_bound : sum_magnitude_bound := h.h_sum_magnitude_bound f_is_additive order_weight_prop_3 gauge connection order_weight_props_3 global_degree_parameter box_twist_asymptotic
  have monodromy_covering_lifts_2 : covering_space_index_bound := h.monodromy_covering_lifts_2 f_is_additive order_weight_prop_2 shrink h_sum_magnitude_bound
  have h_implication_prop_6 : coherent_sheaf_section_nonvanishing := h.h_implication_prop_6 f_is_additive cm_effective_bound dimension_bound_from_chart_and_distortion limit error_term_basic_properties
  have implication_prop_7_2 : nevanlinna_main_theorem := h.implication_prop_7_2 f_is_additive xi_implies lifted_polynomial error_term_basic_properties admissible_axioms_2 monodromy_covering_lifts_2 h_implication_prop_6
  have monodromy_lifts_2 : order_triviality_main := h.monodromy_lifts_2 f_is_additive admissible_axioms_2
  have local_lift_punctured_disk_2 : local_lift_punctured_disk := h.local_lift_punctured_disk_2
  have continuous_lift_convex : continuous_lift_convex_open := h.continuous_lift_convex covering_map_from_cocycle_2 local_lift_punctured_disk_2
  have homotopy_endpoint_cont : homotopy_endpoint_continuity := h.homotopy_endpoint_cont
  have monodromy_covering_lifts : lift_multidisk_convex := h.monodromy_covering_lifts continuous_lift_convex homotopy_endpoint_cont
  have h_monodromy_lift : monomial_order_formula := h.h_monodromy_lift f_is_additive admissible_axioms_2
  have monodromy_lifts : tube_covering_factorization := h.monodromy_lifts f_is_additive admissible_axioms_2
  have multidisk_to_conjugacy : local_conjugacy_near_point := h.multidisk_to_conjugacy monodromy_covering_lifts h_monodromy_lift
  have tower_to_divisor : tube_covering_divisor_property := h.tower_to_divisor error_term_basic_properties h_monodromy_lift monodromy_lifts multidisk_to_conjugacy
  have implication_box_twist_kappa_lambda : tube_covering_kappa_Lambda_property := h.implication_box_twist_kappa_lambda f_is_additive pullback_covering_prop pointwise_bound_discriminant error_term_basic_properties monodromy_covering_lifts h_monodromy_lift
  exact ⟨error_term_basic_properties, admissible_axioms_2, implication_prop_7_2, monodromy_lifts_2, tower_to_divisor, implication_box_twist_kappa_lambda, continuous_lift_convex, homotopy_endpoint_cont⟩

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
