module
public import Proofs.degree_bound_subring
public import Proofs.polynomial_eval_lifting
public import Proofs.kernel_rename_symplectic
public import Proofs.graded_weight_homogeneity
public import Proofs.polynomial_rename_kernel
public import Proofs.aeval_substitution_ideal
public import Proofs.graded_kernel_stability
public import Proofs.graded_kernel_cone
public import Proofs.homogeneous_matrix_kernel_chain

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation

theorem growth_transfer_property {G G' : ℕ → ℕ} (h_level_relation : level_relation 1 G G')
    (h_ideal_membership_5 : matrix_ideal_membership_lifting G) (hR : additive_pair_structure G) : effective_nullstellensatz_condition_graded_kernel_cone G' :=
  conjugacy_growth_transfer
    (main_result_108 polynomial_torsion_lifting_graded_kernel_cone_2 kernel_factors_through_rename_2)
    (ideal_generation_implication_holds polynomial_torsion_lifting_graded_kernel_cone_2) graded_kernel_stability_main
    (opaque_proposition_implication_graded_kernel_cone weighted_homogeneous_component_preservation_graded_kernel_cone_2) main_theorem_18
    h_level_relation h_ideal_membership_5 hR

theorem growth_transfer_property_alt (G G' : ℕ → ℕ) (h_level_relation : level_relation 1 G G')
    (h : approximation_condition_weighted_triple_approximation G ∧ theta_algebraicity_bound_property G ∧ finite_set_extension_ideal_saturation_main_theorems G) : effective_nullstellensatz_condition_graded_kernel_cone G' :=
  growth_transfer_property h_level_relation h.2.1.2.2.2.2.2.1 h.2.2.1

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
