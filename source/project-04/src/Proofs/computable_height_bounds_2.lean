module
public import Proofs.kahler_differential_height
public import Proofs.root_discriminant_bounds
public import Proofs.polynomial_adjoin_uniform_bound
public import Proofs.degree_bound_covering
public import Proofs.subalgebra_sheaf_equiv
public import Proofs.primitive_element_adjoin
public import Proofs.generic_point_specialization
public import Proofs.exterior_power_determinant
public import Proofs.kahler_differential_lift
public import Proofs.local_factorization_nonvanishing
public import Proofs.homogenized_polynomial_eval
public import Proofs.kahler_differential_homogeneous
public import Proofs.primitive_element_existence
public import Proofs.primitive_element_valuation
public import Proofs.kahler_diff_module_rank
public import Proofs.derivation_scalar_restriction
public import Proofs.integral_adjoin_interpolation
public import Proofs.noetherian_finite_generation
public import Proofs.jacobian_space_density
public import Proofs.local_ring_kahler_differentials
public import Proofs.computable_iterated_composition
public import Proofs.kahler_approximation
public import Proofs.kahler_differential_monotone
public import Proofs.regular_specialization
public import Proofs.local_ring_ideal_span
public import Proofs.stalk_sheaf_main_result
public import Proofs.kahler_differential_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem triple_iterate_property_conjunction {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : lift_chain_structure G size_bound_class.entropy_admissibility) :
    (derivation_valuation_main.bivariate_bound_specialization_2 (iterated_99_composition^[3] G) → height_inequality_variant_1 (iterated_99_composition (iterated_99_composition^[3] G))) ∧
      (derivation_valuation_main.bivariate_bound_specialization_1 (iterated_99_composition^[3] G) → height_inequality_variant_2 (iterated_99_composition (iterated_99_composition^[3] G))) := by
  have top := f_is_additive _ (h₀.iterate_f_omega_monotone 0 3)
  have three : iterated_99_composition^[0 + 3] G = iterated_99_composition (iterated_99_composition^[2] G) := Function.iterate_succ_apply' iterated_99_composition 2 G
  have both := conjunction_from_generator_comparison lift_preserves_integral_element_bound main_result_kahler_differential_scheme_theory_3 (h₀.iterate_f_omega_is_fast_growing 2)
  rw [← three] at both
  exact main_result_92 derivations_injective_exterior_pairing_kahler_differential_scheme_theory_3 (local_factorization_nonvanishing_main main_theorem_instance)
    (expansion_chain_implication_holds (coord_to_sheaf_implication_holds main_result_98 local_ring_membership_via_predicate) main_result_79
      (main_result_18 (v_main_result stalk_kahler_basis_holds
        closed_point_kahler_spanning_main exterior_power_kahler_relation_holds)))
    _ _ (lift_of_growth (h₀.iterate_f_omega_is_fast_growing 3)) top both.1 both.2

theorem computable_height_bounds_from_inputs (w : def_convergent_sequence_a) (e : def_convergent_sequence_b) (h : derivation_valuation_main.equal_sums_powers_main) : computable_height_bounds_3 := by
  have a := triple_iterate_property_conjunction w.1 fun _ h => (w.2.2 _ h).boundary_divisor_structure_holds.1
  have b := triple_iterate_property_conjunction e.1 fun _ h => (e.2.2 _ h).weak.boundary_divisor_structure_holds.1
  unfold derivation_valuation_main.equal_sums_powers_main derivation_valuation_main.iterated_growth_fn_1 derivation_valuation_main.iterated_growth_fn_2 at h
  unfold computable_height_bounds_3 error_bound_function_1 error_bound_function_2 derivation_valuation_main.iterated_growth_fn_1 derivation_valuation_main.iterated_growth_fn_2
  exact ⟨⟨computability_preservation_result _ h.2.1, b.1 h.2.2.1⟩, computability_preservation_result _ h.1.1, a.2 h.1.2.2.1⟩

theorem height_bound_conjecture_from_computable_bounds (h : computable_height_bounds_3) : height_bound_conjecture_kahler_differential_scheme_theory :=
  height_bound_implies_rothschild_kahler_differential_scheme_theory_3 (main_result_covering_from_hypotheses (primitive_element_chain_implies_main_hypothesis primitive_element_exists_kahler_differential_scheme_theory_3
    primitive_element_generates_module_result kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 main_V_theorem main_theorem_instance polynomial_clearing_denominators_result
    finite_generation_theta_polynomials_statement) kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 local_ring_membership_via_predicate main_result_79
    closed_point_kahler_spanning_main) _ h.1.2

end bounded_height_framework.V.extended_scheme_height_properties
