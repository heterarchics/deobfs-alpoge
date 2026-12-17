import Proofs.iterated_ackermann_hierarchy
import Proofs.alg_indep_monomials
import Proofs.derivations_algebraic_closure
import Proofs.valuation_subring_spectrum
import Proofs.algebraic_independence_downward
import Proofs.height_growth_iteration
import Proofs.transcendence_height_bounds_2
import Proofs.kahler_differential_main
import Proofs.smooth_proper_resolution
import Proofs.regular_integrally_closed
import Proofs.integrally_closed_height_one
import Proofs.height_one_prime_valuation
import Proofs.kahler_differential_localization
import Proofs.kahler_differential_span_2
import Proofs.diff_form_transfer
import Proofs.irreducible_extension_field
import Proofs.valuation_subring_containment
import Proofs.birational_bundle_instance
import Proofs.homogenization_kernel_map
import Proofs.derivation_transfer_valuation
import Proofs.transcendence_basis_relation
import Proofs.signed_list_valuation

namespace bounded_height_framework.algebraic_independence_derivations

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

theorem step_three : orbit_quotient_type := ack_shifted_satisfies_property bounded_degree_algebraic_independence_assertion (le_refl 16)

theorem number_field_property_isomorphism_invariance : number_field_and_isomorphism_invariance :=
  main_namespace_instance_computable_polynomial_axioms_and_schanuel opaque_transcendence_basis_descent property_v_derivations_basis_kahler_differential_scheme_theory_3 main_result_74

theorem transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_2 : transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_3 := main_implication_chain_instance_algebraic_independence_derivations_3 main_theorem_instance_kahler_differential_scheme_theory
  (main_result_six_hypotheses_kahler_differential_scheme_theory integrally_closed_instance integrally_closed_implies_height_one_valuation_kahler_differential_scheme_theory_4 height_one_prime_is_valuation_subring_theorem
    differential_form_spanning_localization_kahler_differential_scheme_theory_3 instance_kahler_differential_scheme_theory_3 combined_implication_differential_forms_transfer) number_field_property_isomorphism_invariance

theorem malle_conjecture_full_conclusion (h : algebraic_elements_in_adjoin fun n => ack 9 (n + 1)) :
    (height_bound_ackermann_19_transcendence_schanuel ∧ schneider_transcendence_height ∧ main_multivariable_approximation ∧ sign_type_decomposition_exists_sign_decomposition_obstruction) ∧ field_nonvanishing_polynomial fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := ackermann_hierarchy_properties bounded_degree_algebraic_independence_assertion (by norm_num : 9 ≤ 16) le_rfl
    (wronskian_growth_implies_bound_instance _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_2 M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_2 M X gen)⟩,
    swap_zero_linear_maps number_field_property_isomorphism_invariance (main_result_prop_implication_chain_computable_polynomial_axioms_and_schanuel main_multivariable_approximation.homogeneous_polynomial_ideal_implication_holds number_field_property_isomorphism_invariance)
      (second_implication_chain_holds main_multivariable_approximation.ideal_membership_implication_holds number_field_property_isomorphism_invariance) _ point,
    image (proves main_theorem_eval_ring_homomorphism property_v_derivations_basis_kahler_differential_scheme_theory_3) transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_2⟩, point⟩

theorem good_pair_to_element : ∃ (M g : ℕ) (X : transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2 M), 0 < X.n ∧ M ≤ g ∧ X.size_bound_class g ∧ satisfies_global_condition ℚ X.K X.n :=
  existence_of_structured_object_algebraic_independence_derivations_3 (proves main_theorem_eval_ring_homomorphism property_v_derivations_basis_kahler_differential_scheme_theory_3) exists_number_field_with_property_one
    bounded_presentation_property_implies_global_condition

end bounded_height_framework.algebraic_independence_derivations
