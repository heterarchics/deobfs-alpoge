import Proofs.witt_vector_approximation_4

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open bounded_height_framework_2.E.diophantine_approximation_main_2 (main_truncation_properties ghost_map_properties_witt_vector_weight_filtration_2 coeff_support_intersection witt_mul_support_property)

theorem main_p_adic_transfer_property (hH : main_truncation_properties) (hΦ : ghost_map_properties_witt_vector_weight_filtration_2) (hB : coeff_support_intersection) (hW : witt_mul_support_property) (algebra_map_injective_2 : witt_vector_eval_scaling) (h_poly_identity : coeff_weight_membership)
    (hRT : witt_main_implication_chain) (wronskian_vanishing_membership : finsupp_rename_embedding) (bezout_witt_decomp : bezout_decomposition_witt) (hN : parameter_inequality_bounds_diophantine_approximation_main_9) (hC : main_theorem_from_components) (hSc : teichmuller_scalar_property)
    (h_identity_fixes_period : unit_coeff_one_eval_invariance) (scaled_bound : teichmuller_weighted_eval_identity) (hE : weight_exponent_support_bounds) (h_k_prop : nullity_monotonicity) : auxiliary_prop_for_degree_bound :=
  h_k_prop (hC hH hΦ (hRT hH hΦ hB hW algebra_map_injective_2 h_poly_identity) wronskian_vanishing_membership bezout_witt_decomp hN) (hE hH hΦ hSc h_identity_fixes_period scaled_bound)

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
