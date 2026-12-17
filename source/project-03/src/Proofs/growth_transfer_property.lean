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

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation

theorem growth_transfer_property {G G' : ℕ → ℕ} (h_level_relation_2 : level_relation 1 G G')
    (h_ideal_membership_3 : matrix_ideal_membership_lifting G) (hR : additive_pair_structure G) : effective_nullstellensatz_condition_graded_kernel_cone G' :=
  conjugacy_growth_transfer
    (main_result_73 polynomial_torsion_lifting_graded_kernel_cone_2 kernel_factors_through_rename_2)
    (ideal_generation_implication_holds polynomial_torsion_lifting_graded_kernel_cone_2) graded_kernel_stability_main
    (opaque_proposition_implication_graded_kernel_cone weighted_homogeneous_component_preservation_graded_kernel_cone_2) main_theorem_13
    h_level_relation_2 h_ideal_membership_3 hR

theorem growth_transfer_property_alt (G G' : ℕ → ℕ) (h_level_relation_2 : level_relation 1 G G')
    (h : approximation_condition_weighted_triple_approximation G ∧ diophantine_height_bounds G ∧ conjunction_of_six_properties_bounded_integral_presentation G) : effective_nullstellensatz_condition_graded_kernel_cone G' :=
  growth_transfer_property h_level_relation_2 h.2.1.2.2.2.2.2.1 h.2.2.1

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
