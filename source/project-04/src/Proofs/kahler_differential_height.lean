module
public import Proofs.kahler_height_bound_scheme
public import Proofs.kahler_height_bound
public import Proofs.lift_induction_assembly
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 V_structure

theorem lift_of_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : Lift G (iterated_99_composition G) :=
  ⟨hG, fun b => by simpa using hG.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b⟩

theorem conjunction_from_generator_comparison (generator : lift_preserves_property_kahler_differential_scheme_theory)
    (comparison : lift_preserves_property_two_kahler_differential_scheme_theory) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) :
    integral_element_bound_kahler_differential_scheme_theory (iterated_99_composition G) ∧ height_inequality_with_homogeneous (iterated_99_composition G) := by
  have gb := hG.lift_induction_step 0 fun _ h => generator _ _ h
  have nat_div_ceil_inequality := hG.lift_induction_step 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (iterated_99_composition G)^[99 ^ 0] b ≤ iterated_99_composition G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (nat_div_ceil_inequality.next hG) _ top⟩

theorem main_result_kahler_differential_scheme_theory_2 (generator : lift_preserves_property_kahler_differential_scheme_theory) (comparison : lift_preserves_property_two_kahler_differential_scheme_theory)
    (gaussian_space : main_bound_from_hypotheses_kahler_differential_scheme_theory) (bound : lift_implication_chain) (sigma_type_weight_level_sets : ideal_sheaf_local_char_condition)
    (wedge : exterior_power_kahler_relation) (triple_from_pair : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (points : existence_of_algebra_homomorphism_kahler_differential_scheme_theory)
    (value : nonvanishing_polynomial_existence_kahler_differential_scheme_theory) (computability_preservation_result : computability_preservation_algebraic_independence_bounding) (convergent_sequence_result : def_convergent_sequence_a)
    (def_convergent_sequence_b_holds : def_convergent_sequence_b) (weak : height_bound_counting_lift.height_upper_bound_property_with_derivation_valuation) (invariant_2 : height_bound_counting_lift.adelic_transcendence_setup) :
    computability_conjunction_kahler_differential_scheme_theory := by
  obtain ⟨prod_X_over_list, -, predicate_closed_under_iterate⟩ := convergent_sequence_result
  obtain ⟨log2_color_count, -, main_composite_result_from_isomorphism⟩ := def_convergent_sequence_b_holds
  have hw := prod_X_over_list.iterated_99_composition
  have hs := log2_color_count.iterated_99_composition
  obtain ⟨generator_comparison, h_conjunction_2⟩ := conjunction_from_generator_comparison generator comparison prod_X_over_list
  obtain ⟨h_conjunction, gen_comparison_snd⟩ := conjunction_from_generator_comparison generator comparison log2_color_count
  have lw : size_bound_class.entropy_admissibility height_bound_counting_lift.bound_function_1 := (predicate_closed_under_iterate _ fun b => by
    simpa [height_bound_counting_lift.bound_function_1] using prod_X_over_list.pow_99_iterate_bounded_by_f_omega (i := 0) (by norm_num) b).boundary_divisor_structure_holds.1
  have val_le_sup : size_bound_class.entropy_admissibility height_bound_counting_lift.bound_function_2 := (main_composite_result_from_isomorphism _ fun b => by
    simpa [height_bound_counting_lift.bound_function_2] using log2_color_count.pow_99_iterate_bounded_by_f_omega (i := 0) (by norm_num) b).weak.boundary_divisor_structure_holds.1
  have f := gaussian_space sigma_type_weight_level_sets wedge
  exact ⟨⟨computability_preservation_result _ invariant_2.1,
      (bound triple_from_pair points value f _ _ (lift_of_growth hs) val_le_sup h_conjunction gen_comparison_snd).1 invariant_2.2.1⟩,
    computability_preservation_result _ weak.1,
    (bound triple_from_pair points value f _ _ (lift_of_growth hw) lw generator_comparison h_conjunction_2).2 weak.2.1⟩

theorem result_kahler_differential_scheme_theory_2 (model : lift_preserves_height_bound_kahler_differential_scheme_theory)
    (trdeg : property_v_rational_descent) (aux_monotonicity : property_v_derivations_basis_kahler_differential_scheme_theory_2)
    (evaluation : property_v_evaluation_determinant) (log_deriv_pairing : property_v_pair_membership) (computability_preservation_result : computability_preservation_algebraic_independence_bounding)
    (convergent_sequence_result : def_convergent_sequence_a) (weak : height_bound_counting_lift.height_upper_bound_property_with_derivation_valuation) : computable_height_bound_kahler_differential_scheme_theory := by
  obtain ⟨prod_X_over_list, -, predicate_closed_under_iterate⟩ := convergent_sequence_result
  have hw := prod_X_over_list.iterated_99_composition
  have boundary_divisor_structure_holds := (predicate_closed_under_iterate _ fun b => by simpa using prod_X_over_list.pow_99_iterate_bounded_by_f_omega (i := 0) (by norm_num) b).boundary_divisor_structure_holds
  exact ⟨computability_preservation_result _ weak.1, model trdeg aux_monotonicity evaluation log_deriv_pairing _ _ (lift_of_growth hw)
    boundary_divisor_structure_holds.1 boundary_divisor_structure_holds.2.2.2.2.2.2.2.1 boundary_divisor_structure_holds.2.2.1 weak.2.2.2.1⟩

theorem result_kahler_differential_scheme_theory_3 (sized : covering_from_hypotheses) (rule_pair_list : nonempty_divisor_class)
    (rank : kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2) (h_local_ring_membership : local_ring_membership_condition_kahler_differential_scheme_theory) (dense : closed_point_density)
    (parameters : closed_point_kahler_spanning) (conditional_consequences_of_existence_holds : covering_implies_property)
    (h : computability_conjunction_kahler_differential_scheme_theory) : height_bound_conjecture_kahler_differential_scheme_theory :=
  conditional_consequences_of_existence_holds (sized rule_pair_list rank h_local_ring_membership dense parameters) _ h.1.2

theorem result_kahler_differential_scheme_theory_4 (conditional_consequences_of_existence_holds : height_bound_implies_main_kahler_differential_scheme_theory)
    (h : computable_height_bound_kahler_differential_scheme_theory) : property_v_subring_extension :=
  conditional_consequences_of_existence_holds _ h.2

end bounded_height_framework.V.extended_scheme_height_properties
