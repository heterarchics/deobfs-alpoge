import Proofs.orbit_symmetry_extension

namespace bounded_height_framework.E.ultraproduct_transfer_framework
open bounded_height_framework.E.homogeneous_eval_membership_relation

theorem master_conjunction_of_all_properties_axioms_hypotheses_approximation_properties (hV : all_axioms_conjunction_approximation_framework) (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications)
    (indep_transfer : axioms_and_hypotheses_imply_independence_transfer)
    (isometry_dist_eq : axioms_and_hypotheses_imply_isometric_orbit_distance_equality)
    (h_orbit_displacement : axioms_and_hypotheses_imply_orbit_displacement_existence)
    (symmetry_ext : combined_implication_to_symmetry_extension)
    (h_param_monotone : axioms_and_hypotheses_imply_parameter_monotonicity)
    (h_master_symmetry : axioms_hypotheses_master_and_symmetry_imply_iterative_bound)
    (h_axiom_hypotheses : axioms_hypotheses_imply_independent_extension)
    (h_inverse_compat : axioms_hypotheses_imply_inverse_action_compatibility)
    (h_axioms_master : axioms_hypotheses_master_imply_additive_approximation)
    (subadditivity_approx : axioms_hypotheses_master_imply_subadditivity_approximation)
    (h_axioms_hypotheses : axioms_hypotheses_imply_scalar_mul_approximation)
    (axioms_imply_perturbation : axioms_hypotheses_imply_perturbation_approximation)
    (monotonicity_hyp : axioms_hypotheses_imply_monotonicity_approximation)
    (lipschitz_approx_hyp : axioms_hypotheses_imply_lipschitz_composition_approximation) : all_approximation_properties_conjunction_axioms_hypotheses_approximation_properties := by
  have independence_transfer : independence_transfer_property := indep_transfer hV hW
  have approximation_prop_two : isometric_orbit_distance_equality_axioms_hypotheses_approximation_properties_2 := isometry_dist_eq hV hW
  have orbit_disp_axioms : orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 := h_orbit_displacement hV hW
  have h_displacement_reduce : iterative_displacement_reduction := symmetry_ext hV hW hR independence_transfer approximation_prop_two orbit_disp_axioms
  have param_monotonicity : parameter_monotonicity := h_param_monotone hV hW
  have sup_norm_shift_bounds_2 : sup_norm_shift_bounds := h_master_symmetry hV hW hR h_displacement_reduce
  have approximation_props : independent_extension_over_finite_field_axioms_hypotheses_approximation_properties := h_axiom_hypotheses hV hW
  have h_approx_compat : inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties := h_inverse_compat hV hW
  have additive_approx_prop : additive_approximation_property := h_axioms_master hV hW hR
  have subadditivity_approx_prop : subadditivity_approximation_property := subadditivity_approx hV hW hR
  have h_approx_prop_2 : scalar_mul_approximation_property := h_axioms_hypotheses hV hW
  have approximation_hypotheses : perturbation_approximation_property_axioms_hypotheses_approximation_properties := axioms_imply_perturbation hV hW
  have h_mono_approx_hyp : monotonicity_approximation_property_axioms_hypotheses_approximation_properties := monotonicity_hyp hV hW
  have h_lipschitz_composition : lipschitz_composition_approximation_property := lipschitz_approx_hyp hV hW
  exact ⟨independence_transfer, approximation_prop_two, orbit_disp_axioms, h_displacement_reduce, sup_norm_shift_bounds_2, param_monotonicity, approximation_props, h_approx_compat, additive_approx_prop,
    subadditivity_approx_prop, h_approx_prop_2, approximation_hypotheses, h_mono_approx_hyp, h_lipschitz_composition⟩

end bounded_height_framework.E.ultraproduct_transfer_framework
