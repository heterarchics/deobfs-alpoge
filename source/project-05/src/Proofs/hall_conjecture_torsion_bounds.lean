module
public import Proofs.height_bound_chain
public import Proofs.single_sequence_growth_bounds
public import Proofs.quartic_form_height_bound
public import Proofs.elliptic_curve_height_bounds
public import Proofs.duplication_map_iteration
public import Proofs.elliptic_duplication_height
public import Proofs.log_discriminant_prime_bounds
public import Proofs.height_inequality_lattice
public import Proofs.bounded_height_point_count
public import Proofs.height_reciprocal_bound
public import Proofs.valuation_height_bounds_17
public import Proofs.quadratic_form_bounds_3
public import Proofs.gcd_scaling_torsion_bound
public import Proofs.duplication_map_iteration_2
public import Proofs.elliptic_curve_height_bounds_2
public import Proofs.discriminant_height_bound_3
public import Proofs.weierstrass_variable_change
public import Proofs.height_isogeny_bounds
public import Proofs.primitive_recursive_closure_3
public import Proofs.hall_conjecture_radical

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem height_approximation_bound_at_eight : height_approximation_special_instance :=
  log_norm_bound_implies_special_instance log_norm_quartic_bound_at_fifteen main_implication_chain_2

theorem algebraic_to_opaque1 : prop_height_lower_bound_from_hall :=
  non_torsion_height_bound_full_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2
    log_norm_implies_determinant_bound main_result_5 main_discriminant_bound_theorem
    non_torsion_height_lower_bound bounded_height_point_count_main conclusion_prop_a_holds
    main_conclusion_prop_b

theorem algebraic_to_opaque2 : prop_log_discriminant_height_from_hall :=
  fun K hK ↦ canonical_height_to_log_discriminant_bound _ (algebraic_to_opaque1 K hK)

theorem bound_combined : prop_torsion_order_bounded_from_hall :=
  conclusion_prop_c_from_partial_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2
    log_norm_implies_determinant_bound main_result_5 main_discriminant_bound_theorem
    bounded_height_point_count_main main_theorem_instance_valuation_height_bounds_5_3 main_result_torsion_order_bounded

theorem bound_quadratic : prop_torsion_subgroup_bounded_from_hall :=
  fun K hK ↦ conclusion_prop_e_main _ doubling_proportional_to_map_main (bound_combined K hK)

theorem final_bound_valuation_height_bounds_5_3 : final_bound_proposition := fun K c hK hc ↦
  main_theorem_24 c (combined_bound_valuation_height_bounds_5_2 K) (quadratic_bound_valuation_height_bounds_5 K) hc (algebraic_to_opaque1 K hK)
    height_approximation_bound_at_eight height_axioms_bundle_assembled.2.2.1 height_axioms_bundle_assembled.2.1
    (bound_quadratic K hK)

theorem opaque_transform : canonical_height_transform_proposition := fun K hK ↦
  conclusion_prop_i_proof _ (algebraic_to_opaque1 K hK)
    (opaque_conclusion_at_twelve_log36 weierstrass_bounded_sixth_power_divisor variable_change_additive_map_valuation_height_bounds_5_2)
    height_axioms_bundle_assembled height_shift_bounded_main

theorem septic_bound_composition_one (K : ℕ → ℕ) (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    canonical_height_lower_bound_valuation_height_bounds_5_2 (bound_function_1 (septic_bound_K K 1)) :=
  algebraic_to_opaque1 _ (main_theorem_9 _ (single_sequence_result_b K hK))

theorem septic_bound_composition_two (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    log_discriminant_height_bound_valuation_height_bounds_5 (epsilon_six (septic_bound_K K 1)) :=
  algebraic_to_opaque2 _ (main_theorem_9 _ (single_sequence_result_b K hK))

theorem abc_composed_bound_via_septic_K (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    torsion_order_bounded (combined_bound_valuation_height_bounds_5_3 (septic_bound_K K 1)) :=
  bound_combined _ (main_theorem_9 _ (single_sequence_result_b K hK))

theorem abc_quadratic_bound_via_septic_K (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    torsion_subgroup_bounded (quadratic_bound_valuation_height_bounds_5 (septic_bound_K K 1)) :=
  bound_quadratic _ (main_theorem_9 _ (single_sequence_result_b K hK))

theorem abc_final_bound_at_index_c (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : elliptic_curve_height_bound_property c) :
    mordell_finitely_generated_bound (final_bound_valuation_height_bounds_5_4 (septic_bound_K K 1) c) :=
  final_bound_valuation_height_bounds_5_3 _ c (main_theorem_9 _ (single_sequence_result_b K hK)) hc

theorem abc_canonical_height_bound_via_septic_K (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    canonical_height_lower_bound_property (epsilon_seventy_eight (septic_bound_K K 1)) :=
  opaque_transform _ (main_theorem_9 _ (single_sequence_result_b K hK))

end valuation_height_bounds_4
