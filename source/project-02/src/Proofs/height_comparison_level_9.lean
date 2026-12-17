import Proofs.valuation_bounded_poly
import Proofs.valuation_subring_height_2
import Proofs.residue_ball_valuation
import Proofs.ultraproduct_valuation_implication
import Proofs.valuation_subring_lift_3
import Proofs.valuation_subring_scaling
import Proofs.bounded_set_height_condition
import Proofs.derivation_valuation_bound_3
import Proofs.derivation_kernel_genus_bound
import Proofs.ultraproduct_valuation_2
import Proofs.ultraproduct_alg_closed
import Proofs.derivation_lift
import Proofs.solution_lifting_step
import Proofs.valuation_secondary
import Proofs.trivial_level5_implication
import Proofs.linear_independent_specialization
import Proofs.valuation_limit_membership
import Proofs.ultrafilter_transfer
import Proofs.specialization_level_config
import Proofs.valuation_unit_lifting
import Proofs.derivation_valuation_proportional
import Proofs.derivation_valuation_bounds_3

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open ultraproduct_valuation_hierarchy

theorem height_comparison_between_forms_at_level_9 (h : condition_level_9_with_descend) : smooth_proper_integral_curve.height_comparison_between_forms :=
  have h0 : condition_level_1_ultraproduct_valuation_hierarchy := ⟨h⟩
  have h1 : condition_level_2_ultraproduct_valuation_hierarchy := ⟨h0, condition_level_one_implies_bounded_polynomial_data h0⟩
  have h2 : condition_level_3_ultraproduct_valuation_hierarchy := ⟨h1, implies_main_conclusions h1⟩
  have h3 : condition_level_4_ultraproduct_valuation_hierarchy := ⟨h2, main_implication_ultraproduct_valuation_hierarchy h2⟩
  have h4 : condition_level_5_ultraproduct_valuation_hierarchy := ⟨h3, opaque_implication_ultraproduct_valuation_hierarchy_2 h3⟩
  have h5 : condition_level_6_ultraproduct_valuation_hierarchy := ⟨h4, valuation_subring_unique_point_from_level_5 h4⟩
  have reduction_coordinate_height_dichotomy : condition_level_7 := ⟨h5, indexed_family_depends_on_condition_level_6 h5⟩
  have h7 : condition_level_8_ultraproduct_valuation_hierarchy := ⟨reduction_coordinate_height_dichotomy, condition_level_7_implies_bounded_set_with_height_condition reduction_coordinate_height_dichotomy⟩
  have z_sub_x_ne_zero : condition_level_9 := ⟨h7, condition_level_8_implies_mth_power_condition h7⟩
  have h_sub_ne_zero : prop_level_11_valuation_approximation_hierarchy_2 := ⟨z_sub_x_ne_zero, condition_level_nine_implies_genus_bound z_sub_x_ne_zero⟩
  have eval_sum_result_2 : level1_prop_with_derivation_discriminant := ⟨h_sub_ne_zero, opaque_implication_ultraproduct_valuation_hierarchy_3 h_sub_ne_zero⟩
  have hd_one_one : level2_prop_with_ultraproduct_algebraic_closure := ⟨eval_sum_result_2, ultraproduct_algebraic_closure_main eval_sum_result_2⟩
  have h12 : level3_prop_with_derivation_lift_to_limit := ⟨hd_one_one, main_result_151 hd_one_one⟩
  have h13 : level4_prop_with_derivation_solution_lifting := ⟨h12, level3_implies_solution_lifting h12⟩
  have one_minus_s_sq : level5_prop_structure := ⟨h13, valuation_secondary_result h13⟩
  have h_pow_le_3 : level6_prop_structure := ⟨one_minus_s_sq, trivial_level5_implication one_minus_s_sq⟩
  have pow_k_eq_16 : level7_prop_structure := ⟨h_pow_le_3, level6_prop_implies_linear_independent_specialization h_pow_le_3⟩
  have apply_bound_lemma : prop_level_18 := ⟨pow_k_eq_16, valuation_subring_limit_membership_from_level7 pow_k_eq_16⟩
  have one_le_pow_eighteen : level9_prop_structure := ⟨apply_bound_lemma, prop_level_2_implies_main_result apply_bound_lemma⟩
  have u_pow_pos : level10_prop_structure := ⟨one_le_pow_eighteen, level9_prop_implies_good_configuration one_le_pow_eighteen⟩
  have h_pow_le_pow_9 : level11_prop_structure := ⟨u_pow_pos, trivial_implication_ultraproduct_valuation_hierarchy u_pow_pos⟩
  have h21 : level12_prop_structure := ⟨h_pow_le_pow_9, level11_implies_coefficient_conditions h_pow_le_pow_9⟩
  prop_level_13_implies_weighted_family_ultraproduct_valuation_hierarchy h21

end bounded_height_framework.filter_structure_shift_lift_convexity
