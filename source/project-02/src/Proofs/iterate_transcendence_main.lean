import Proofs.ackermann_bound_props
import Proofs.iterate_height_bound_convergence
import Proofs.iterate_admissibility_conjectures
import Proofs.growth_composition_bounds
import Proofs.sigma_height_bound
import Proofs.derivation_bound_lower_bound
import Proofs.fast_growing_iterate_bounds
import Proofs.tower_bound_properties
import Proofs.bounded_height_growth
import Proofs.oracle_degree_bound_2

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.E bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem iterate_property_monotone {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : good_function_structure_probabilistic_independence_bounds G) {k n : ℕ} (hk : k ≤ n)
    (h : lift_chain_structure (iterated_99_composition^[k] G) P) : lift_chain_structure (iterated_99_composition^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.iterate_f_omega_monotone k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem main_result_96 (gate : iterate3_reaches_main_bounding_property) (monomial_instance : iterate4_reaches_boundary_divisor_structure) (all : iterate7_reaches_all_height_bounds_conjunction)
    (quot : lift_iterate_seven_bound) (field : lift_iterate_dominance) (product : prop_8_trivial_predicate) (next : iterate8_reaches_height_bounded_jacobian_perturbation)
    (trivial_field_data : iterate_ninety_nine_bound) (zero : lift_iterated_growth_bound) (triple_from_pair : iterate_reaches_height_lower_bound_at_8) (nonempty_extension_existence_valuation_ideal_multiplicative_properties : iterate_reaches_system_height_bound_at_8)
    (degree_shift_sum : iterate_reaches_system_height_transfer_at_8) (root : iterate_reaches_polynomial_root_height_bound_at_8) (lang : iterate_lift_bound_lemma) (good : derivation_bound_via_ackermann)
    (computable_pred_prime_specialization : ackermann_bound_computability) (le : iterate_bound_prop_iterated_operator_height_bounds) : def_convergent_sequence_a := by
  refine ⟨good, computable_pred_prime_specialization, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := fst_of_fin_prod e_base_sequence combined_degree_bound_bounded_height_framework finite_type_bound_property_for_base_sequence oracle_property_combined_degree_bound_relation
  have above : ∀ b, iterated_99_composition^[8] (tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework = G at h₀ hc above
  have h_iterate_bound_24 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, iterate_reaches_property k P → k ≤ 8 → P G' := fun hP hk =>
    iterate_property_monotone h₀ hk (hP G h₀ hc) G' above
  exact ⟨h_iterate_bound_24 monomial_instance (by norm_num), h_iterate_bound_24 all (by norm_num), h_iterate_bound_24 quot le_rfl, h_iterate_bound_24 field le_rfl, h_iterate_bound_24 gate (by norm_num),
    h_iterate_bound_24 product le_rfl, h_iterate_bound_24 next le_rfl, h_iterate_bound_24 trivial_field_data le_rfl, h_iterate_bound_24 zero le_rfl, h_iterate_bound_24 triple_from_pair le_rfl, h_iterate_bound_24 nonempty_extension_existence_valuation_ideal_multiplicative_properties le_rfl,
    h_iterate_bound_24 degree_shift_sum le_rfl, h_iterate_bound_24 root le_rfl, h_iterate_bound_24 lang le_rfl⟩

theorem mono_implies (mono : monotone_degree_bound_for_iterates) : main_implication_statement_height_bound_framework_3 := by
  intro blocks G G' hL quot nonempty_extension_existence_valuation_ideal_multiplicative_properties degree_shift_sum d
  have hN := bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system.lift_transfer_property_pls_height_bound_system_3 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot nonempty_extension_existence_valuation_ideal_multiplicative_properties
    degree_shift_sum
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system.pls_implies_shifted_van_der_corput_instance bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system.main_result_pls_height_bound_system _ d
      (hL.1.iterate (by norm_num)) hN)

theorem main_result_part2 (base : ackermann_composite_growth) (computable_pred_prime_specialization : computability_of_iterated_ackermann_composition) (adjoin : conjecture_2_iterated_germ_extension)
    (pole : conjecture_4a_iterate_admissibility_padic_matrix) (sub_fin_succ : conjecture_4b_iterate_admissibility_iterated_bound) (all : conjecture_9_iterate_admissibility) (quot : iterate_nine_bound_2)
    (field : iterate_lift_from_bound) (val_ev_dominated_by_const : prop_a_shift_difference_iterate_admissibility) (lang : prop_b_height_bound_additive_error_iterate_admissibility) (main_result_height_bound_roth_theorem_6 : prop_c_finiteness_special_set_iterate_admissibility)
    (root : prop_d_polynomial_root_preservation_iterate_admissibility) (minpoly : prop_e_minpoly_degree_bound_iterate_admissibility) (transfer : prop_f_iterate_admissibility_valuation_lower_bound) (kernel : prop_g_iterate_admissibility_number_field_linear_dependence)
    (relative : prop_h_iterate_admissibility_algebraic_dependence_height) (push : iterate_growth_preservation) : def_convergent_sequence_b := by
  have hconst : iterated_ackermann_composition = iterated_99_composition^[10] ackermann_composite := rfl
  refine ⟨hconst ▸ base.1.iterate_pair_distinct 10, computable_pred_prime_specialization, ?_⟩
  rw [hconst]
  have hA : admissible_growth_conditions ackermann_composite := base
  generalize ackermann_composite = A at hA
  intro G hG
  have h_iterate_admissible : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, iterate_admissibility k P → k ≤ 10 → P G := fun hP hk =>
    iterate_property_monotone hA.1 hk (hP A hA) G hG
  have cyclic_shift_option : ∀ {P : (ℕ → ℕ) → Prop}, lift_chain_structure A P → P G := fun hP =>
    iterate_property_monotone (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨cyclic_shift_option hA.2.1, cyclic_shift_option hA.2.2.1, h_iterate_admissible adjoin (by norm_num), cyclic_shift_option hA.2.2.2, h_iterate_admissible pole (by norm_num),
    h_iterate_admissible sub_fin_succ (by norm_num), h_iterate_admissible all (by norm_num), h_iterate_admissible quot le_rfl, h_iterate_admissible field le_rfl, h_iterate_admissible val_ev_dominated_by_const le_rfl,
    h_iterate_admissible (P := fun G => parametrized_height_bounds.height_bound_with_additive_error G G) lang le_rfl, h_iterate_admissible main_result_height_bound_roth_theorem_6 (by norm_num), h_iterate_admissible root (by norm_num), h_iterate_admissible minpoly (by norm_num),
    h_iterate_admissible transfer (by norm_num), h_iterate_admissible kernel (by norm_num), h_iterate_admissible relative (by norm_num), h_iterate_admissible push (by norm_num)⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
