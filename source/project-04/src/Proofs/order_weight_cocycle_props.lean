import Proofs.covering_group_action

namespace bounded_height_framework.height_bound_conjectures_2.Order

def order_prop_1_order_weight_and_properties_2 : Prop := support_function_variation → order_cocycle_existence

def order_prop_2 : Prop := order_cocycle_existence → group_cocycle_existence

def order_prop_3_order_weight_and_properties_2 : Prop := rigidity_property → weight_consistency_axioms

def order_prop_4_order_weight_and_properties_2 : Prop := rigidity_property → weight_consistency_axioms → conjugacy_annihilates_zpowers

def order_prop_5_order_weight_and_properties_2 : Prop := rigidity_property → weight_consistency_axioms → conjugacy_annihilates_zpowers → holds_for_generators

def order_prop_6_order_weight_and_properties_2 : Prop := rigidity_property → weight_consistency_axioms → transvection_preserves_invariant

def order_prop_7_order_weight_and_properties_2 : Prop := transvection_extension → transvection_preserves_invariant → induction_on_permutations → order_preserving_lift_exists

def order_prop_8_order_weight_and_properties_2 : Prop := rigidity_property → automorphism_group_residual

def order_prop_9 : Prop := group_cocycle_existence → holds_for_generators → subset_generator_properties → order_preserving_lift_exists → automorphism_group_residual → cohomological_data_exists

def order_prop_10_order_weight_and_properties_2 : Prop := holomorphic_lifting_property_order_weight_and_properties_3 → log_norm_laplacian_identity_order_weight_and_properties_2 → order_condition_log_sum

def order_prop_11_order_weight_and_properties_2 : Prop := order_condition_log_sum → bounded_bilinear_sum_bound → order_condition_full

def box_condition_implies_residue_integral_formula : Prop := entropy_admissibility → residue_integral_formula

def residue_formula_and_log_growth_implies_laplacian_bound : Prop := residue_integral_formula → log_growth_lower_bound → weight_sum_upper_bound

def residue_laplacian_vanishing_implies_sum_of_masses : Prop := residue_integral_formula → weight_sum_upper_bound → circle_integral_vanishing → sum_of_masses_bound

def box_condition_implies_differentiable_limit_theorem : Prop := entropy_admissibility → differentiable_limit_theorem

def flat_valuation_multiplicativity : Prop := cohomological_data_exists → covering_map_from_cocycle → main_existence_statement_order_weight_and_properties → orderability_in_high_dim

def box_condition_implies_local_trivialization_property : Prop := entropy_admissibility → order_local_trivialization_property_order_weight_and_properties_3

def box_condition_implies_norm_bound_property : Prop := entropy_admissibility → height_conjectures_and_cross_ratio

def order_prop_3_order_weight_and_properties_3 : Prop := entropy_admissibility → finite_dim_eval_bound → order_discriminant_nonvanishing_property

def order_prop_4_section_nonvanishing : Prop := entropy_admissibility → order_local_trivialization_property_order_weight_and_properties_3 → differentiable_limit_theorem → finite_places_bijection

def order_prop_5_order_weight_and_properties_3 : Prop := entropy_admissibility → order_continuous_injective_property_order_weight_and_properties_3 → height_conjectures_and_cross_ratio → order_discriminant_nonvanishing_property → finite_places_bijection → order_degree_growth_property

def order_prop_6_order_weight_and_properties_3 : Prop := entropy_admissibility → order_local_trivialization_property_order_weight_and_properties_3 → good_hypothesis

def order_prop_7_order_weight_and_properties_3 : Prop := entropy_admissibility → order_local_trivialization_property_order_weight_and_properties_3 → order_one_dim_cover_property

def order_prop_8_order_weight_and_properties_3 : Prop := entropy_admissibility → order_one_dim_cover_property → holomorphic_lifting_property_order_weight_and_properties_3 → zero_set_finiteness → order_finite_vanishing_property

def relation_preserves_property_i : Prop := entropy_admissibility → nonzero_element_with_property

def order_prop_10_order_weight_and_properties_3 : Prop := entropy_admissibility → order_one_dim_cover_property → order_condition_full → smooth_partition_of_unity_order_weight_and_properties_2 → subadditive_monotone_functional

def order_prop_11_order_weight_and_properties_3 : Prop := order_one_dim_cover_property → order_condition_full → order_log_measure_existence_property

def order_prop_12_order_weight_and_properties : Prop := entropy_admissibility → order_one_dim_cover_property → order_smooth_measure_bound_property

def order_prop_13_order_weight_and_properties : Prop := entropy_admissibility → order_one_dim_cover_property → order_smooth_measure_bound_property → order_path_integral_bound_property

def order_prop_14 : Prop := entropy_admissibility → order_smooth_measure_bound_property → order_path_integral_bound_property → order_circle_integral_formula_property → spectral_gap_estimate

def order_prop_15 : Prop := entropy_admissibility → order_one_dim_cover_property → subadditive_monotone_functional → order_log_measure_existence_property → order_smooth_measure_bound_property → spectral_gap_estimate → sum_of_masses_bound → spectral_sum_bound_order_weight_and_properties

def order_prop_16 : Prop := entropy_admissibility → order_log_transform_property → order_finite_vanishing_property → nonzero_element_with_property → spectral_sum_bound_order_weight_and_properties → height_ratio_bound_order_weight_and_properties

def order_chain_hypothesis : Prop := entropy_admissibility → order_continuous_injective_property_order_weight_and_properties_3 → order_local_trivialization_property_order_weight_and_properties_3 → order_degree_growth_property → good_hypothesis → height_ratio_bound_order_weight_and_properties → field_extension_property_order_weight_and_properties

def lift_implies_transfer : Prop := entropy_admissibility → auxiliary_transfer_statement

structure conjunction_bundle_main_implication_framework : Prop where
  support_var : support_function_variation
  order_weight_properties : order_prop_1_order_weight_and_properties_2
  order_prop_two : order_prop_2
  normalForm : rigidity_property
  branch : order_prop_3_order_weight_and_properties_2
  integral_power_in_subalgebra : order_prop_4_order_weight_and_properties_2
  order_weight_prop_5 : order_prop_5_order_weight_and_properties_2
  subset_gen_props : subset_generator_properties
  transvection_ext : transvection_extension
  order_weight : order_prop_6_order_weight_and_properties_2
  induction_on_perms : induction_on_permutations
  order_weight_props_2 : order_prop_7_order_weight_and_properties_2
  residual : order_prop_8_order_weight_and_properties_2
  order_prop_nine_2 : order_prop_9
  covering_map_from_cocycle_2 : covering_map_from_cocycle
  lifting_order_weight : holomorphic_lifting_property_order_weight_and_properties_3
  cone_height : log_norm_laplacian_identity_order_weight_and_properties_2
  order_weight_prop_4 : order_prop_10_order_weight_and_properties_2
  bil_sum_bound : bounded_bilinear_sum_bound
  order_prop_11_weight : order_prop_11_order_weight_and_properties_2
  box_implies_residue_formula : box_condition_implies_residue_integral_formula
  log_growth_lower_bound_2 : log_growth_lower_bound
  mass : residue_formula_and_log_growth_implies_laplacian_bound
  circle_integral_vanishing_2 : circle_integral_vanishing
  global_degree_parameter : residue_laplacian_vanishing_implies_sum_of_masses
  zero_set_finiteness_2 : zero_set_finiteness
  partition : smooth_partition_of_unity_order_weight_and_properties_2
  box_implies_diff_limit : box_condition_implies_differentiable_limit_theorem
  finite_dim_eval_bound_2 : finite_dim_eval_bound
  order_weight_props : main_existence_statement_order_weight_and_properties
  analytic_solution_data : flat_valuation_multiplicativity
  log_transform_prop : order_log_transform_property
  order_weight_prop : order_continuous_injective_property_order_weight_and_properties_3
  xi_implies : box_condition_implies_local_trivialization_property
  cm_effective_bound : box_condition_implies_norm_bound_property
  dimension_bound_from_chart_and_distortion : order_prop_3_order_weight_and_properties_3
  limit : order_prop_4_section_nonvanishing
  local_boundedness_to_linear_independence_implication : order_prop_5_order_weight_and_properties_3
  lifted_polynomial : order_prop_6_order_weight_and_properties_3
  order_weight_prop_3 : order_prop_7_order_weight_and_properties_3
  order_weight_prop_2 : order_prop_8_order_weight_and_properties_3
  shrink : relation_preserves_property_i
  gauge : order_prop_10_order_weight_and_properties_3
  connection : order_prop_11_order_weight_and_properties_3
  order_weight_props_3 : order_prop_12_order_weight_and_properties
  exponent_bound_quadratic_form_bounds_2 : order_prop_13_order_weight_and_properties
  circle_integral_prop : order_circle_integral_formula_property
  period : order_prop_14
  order_prop_15_2 : order_prop_15
  combined_degree_parameter_is : order_prop_16
  order_chain_hyp : order_chain_hypothesis

theorem order_structure_implies_implication (h : conjunction_bundle_main_implication_framework) : lift_implies_transfer := fun f_is_additive => by
  have support_var : support_function_variation := h.support_var
  have order_weight_properties : order_cocycle_existence := h.order_weight_properties support_var
  have order_prop_two : group_cocycle_existence := h.order_prop_two order_weight_properties
  have normalForm : rigidity_property := h.normalForm
  have branch : weight_consistency_axioms := h.branch normalForm
  have integral_power_in_subalgebra : conjugacy_annihilates_zpowers := h.integral_power_in_subalgebra normalForm branch
  have order_weight_prop_5 : holds_for_generators := h.order_weight_prop_5 normalForm branch integral_power_in_subalgebra
  have subset_gen_props : subset_generator_properties := h.subset_gen_props
  have transvection_ext : transvection_extension := h.transvection_ext
  have order_weight : transvection_preserves_invariant := h.order_weight normalForm branch
  have induction_on_perms : induction_on_permutations := h.induction_on_perms
  have order_weight_props_2 : order_preserving_lift_exists := h.order_weight_props_2 transvection_ext order_weight induction_on_perms
  have residual : automorphism_group_residual := h.residual normalForm
  have order_prop_nine_2 : cohomological_data_exists := h.order_prop_nine_2 order_prop_two order_weight_prop_5 subset_gen_props order_weight_props_2 residual
  have covering_map_from_cocycle_2 : covering_map_from_cocycle := h.covering_map_from_cocycle_2
  have lifting_order_weight : holomorphic_lifting_property_order_weight_and_properties_3 := h.lifting_order_weight
  have cone_height : log_norm_laplacian_identity_order_weight_and_properties_2 := h.cone_height
  have order_weight_prop_4 : order_condition_log_sum := h.order_weight_prop_4 lifting_order_weight cone_height
  have bil_sum_bound : bounded_bilinear_sum_bound := h.bil_sum_bound
  have order_prop_11_weight : order_condition_full := h.order_prop_11_weight order_weight_prop_4 bil_sum_bound
  have box_implies_residue_formula : residue_integral_formula := h.box_implies_residue_formula f_is_additive
  have log_growth_lower_bound_2 : log_growth_lower_bound := h.log_growth_lower_bound_2
  have mass : weight_sum_upper_bound := h.mass box_implies_residue_formula log_growth_lower_bound_2
  have circle_integral_vanishing_2 : circle_integral_vanishing := h.circle_integral_vanishing_2
  have global_degree_parameter : sum_of_masses_bound := h.global_degree_parameter box_implies_residue_formula mass circle_integral_vanishing_2
  have zero_set_finiteness_2 : zero_set_finiteness := h.zero_set_finiteness_2
  have partition : smooth_partition_of_unity_order_weight_and_properties_2 := h.partition
  have box_implies_diff_limit : differentiable_limit_theorem := h.box_implies_diff_limit f_is_additive
  have finite_dim_eval_bound_2 : finite_dim_eval_bound := h.finite_dim_eval_bound_2
  have order_weight_props : main_existence_statement_order_weight_and_properties := h.order_weight_props
  have analytic_solution_data : orderability_in_high_dim := h.analytic_solution_data order_prop_nine_2 covering_map_from_cocycle_2 order_weight_props
  have log_transform_prop : order_log_transform_property := h.log_transform_prop
  have order_weight_prop : order_continuous_injective_property_order_weight_and_properties_3 := h.order_weight_prop
  have xi_implies : order_local_trivialization_property_order_weight_and_properties_3 := h.xi_implies f_is_additive
  have cm_effective_bound : height_conjectures_and_cross_ratio := h.cm_effective_bound f_is_additive
  have dimension_bound_from_chart_and_distortion : order_discriminant_nonvanishing_property := h.dimension_bound_from_chart_and_distortion f_is_additive finite_dim_eval_bound_2
  have limit : finite_places_bijection := h.limit f_is_additive xi_implies box_implies_diff_limit
  have local_boundedness_to_linear_independence_implication : order_degree_growth_property := h.local_boundedness_to_linear_independence_implication f_is_additive order_weight_prop cm_effective_bound dimension_bound_from_chart_and_distortion limit
  have lifted_polynomial : good_hypothesis := h.lifted_polynomial f_is_additive xi_implies
  have order_weight_prop_3 : order_one_dim_cover_property := h.order_weight_prop_3 f_is_additive xi_implies
  have order_weight_prop_2 : order_finite_vanishing_property := h.order_weight_prop_2 f_is_additive order_weight_prop_3 lifting_order_weight zero_set_finiteness_2
  have shrink : nonzero_element_with_property := h.shrink f_is_additive
  have gauge : subadditive_monotone_functional := h.gauge f_is_additive order_weight_prop_3 order_prop_11_weight partition
  have connection : order_log_measure_existence_property := h.connection order_weight_prop_3 order_prop_11_weight
  have order_weight_props_3 : order_smooth_measure_bound_property := h.order_weight_props_3 f_is_additive order_weight_prop_3
  have exponent_bound_quadratic_form_bounds_2 : order_path_integral_bound_property := h.exponent_bound_quadratic_form_bounds_2 f_is_additive order_weight_prop_3 order_weight_props_3
  have circle_integral_prop : order_circle_integral_formula_property := h.circle_integral_prop
  have period : spectral_gap_estimate := h.period f_is_additive order_weight_props_3 exponent_bound_quadratic_form_bounds_2 circle_integral_prop
  have order_prop_15_2 : spectral_sum_bound_order_weight_and_properties := h.order_prop_15_2 f_is_additive order_weight_prop_3 gauge connection order_weight_props_3 period global_degree_parameter
  have combined_degree_parameter_is : height_ratio_bound_order_weight_and_properties := h.combined_degree_parameter_is f_is_additive log_transform_prop order_weight_prop_2 shrink order_prop_15_2
  have order_chain_hyp : field_extension_property_order_weight_and_properties := h.order_chain_hyp f_is_additive order_weight_prop xi_implies local_boundedness_to_linear_independence_implication lifted_polynomial combined_degree_parameter_is
  exact fun d => (analytic_solution_data d).elim fun A => ⟨A.F, order_chain_hyp d A⟩

end bounded_height_framework.height_bound_conjectures_2.Order
