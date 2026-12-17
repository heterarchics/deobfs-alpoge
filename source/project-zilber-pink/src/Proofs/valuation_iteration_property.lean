import Proofs.iterated_approximation_bundle
import Proofs.homogeneous_vanishing_growth
import Proofs.algebraic_integrality_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.holds_free_lattice_evaluation
variable (H : idempotent_projection_properties) {F : ℕ → ℕ} (g : fast_growing_structure F)
include H g
theorem growth_rate_existence : jacobian_determinant_bound_group_action_analytic_solution F :=
  homogeneous_vanishing_approximation.growth_rate_existence ⟨H.lv, H.le_H_plus_one_times_pi, H.action_preserves_subspace_and_rank, H.field_special_element_in_closure, H.mul_e2_eq_self, H.it, H.ho, H.commutator_x, H.ja, H.pr, H.id, growth_bound_via_nonvanishing_function_nine_iteration_approximation H, main_hypotheses_bundle_automorphic_transfer_framework_2.implies_target_from_hypothesis (big_theorem H) H.h2⟩ (result_at_20 H) g
theorem final_growth_property : double_iteration_property F := algebraic_integrality_bounds.final_growth_property H.mul_e2_eq_self H.commutator_x H.pr (opaque_decomposition_existence H) g (growth_rate_existence H g)
theorem all : main_disjunction_or_reduction F → bounded_approx_implies_f F → unconditional_main_result_approximation_hypotheses_valuation_definitions F → pointwise_valuation_closure F → orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → self_referential_property F → transfer_from_height_to_finiteness (iterate_99^[9] F) := result_after_nine_iterations H (fun _ => final_growth_property H) g
theorem main_application_U : main_disjunction_or_reduction F → bounded_approx_implies_f F → unconditional_main_result_approximation_hypotheses_valuation_definitions F → pointwise_valuation_closure F → orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → self_referential_property F → exists_auxiliary_structure (iterate_99^[9] (iterate_99^[9] F)) := double_iterated_nine_property H (fun _ => final_growth_property H) g
end fast_growing_bounds_algebraic.irreducible_triple_structure.holds_free_lattice_evaluation
