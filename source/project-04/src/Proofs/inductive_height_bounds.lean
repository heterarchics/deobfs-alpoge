import Proofs.iterated_height_bounds
import Proofs.rational_subalgebra_model
import Proofs.valuation_integrality_derivations
import Proofs.lift_height_bounds
import Proofs.cone_valuation_inequality_2
import Proofs.colon_submodule_avoidance
import Proofs.integrally_closed_instances

namespace bounded_height_framework.transcendence_height_bounds

open V.algebraic_independence_bounding height_bound_conjectures_2 height_bound_conjectures_2.Cone gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

theorem approximation_condition_for_constant : good_function_structure_probabilistic_independence_bounds const := by
  have eq : const = iterated_99_composition^[14] V.height_bound_framework_2.iterated_ackermann_composition := by
    rw [const, V.height_bound_framework_2.iterated_ackermann_composition, ← Function.iterate_add_apply]
  rw [eq]
  exact diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.def_convergent_sequence_b_holds.1.iterate_f_omega_is_fast_growing 14

theorem opaque_growth_implies_opaque {G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) : valuation_subring_avoidance_conjecture :=
  have t := reduction_axioms.hypotheses_imply_conclusion (h₀.iterate_f_omega_is_fast_growing 3) fun _ h => triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩
  main_theorem_statement_transcendence_height_bounds_2 (fun B => integrally_closed_instances.formally_smooth_integrally_closed ℚ B) local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_3
    (Cone.seq_elem.divisors Cone.seq_elem.present
      (reduction_axioms.seq_elem.lift_preservation_theorems t.rational_scaling t.distinguished_elements_valuation_2 t.wronskian_indep)
      (reduction_axioms.seq_elem.triple_implication_lift t.distinguished_elements_valuation_2 t.dual t.ext))

theorem main_inductive_step_unconditional : main_inductive_step_transcendence_height_bounds_2 :=
  have weighted_tree_extension := cone_main_combined_theorem opaque_instance_construction (cone_main_result_cone_fundamental_theory_4 opaque_instance_construction) (cone_main_result_cone_fundamental_theory_7 opaque_instance_construction)
  main_construction_under_atlas_and_cocycles opaque_instance_construction (cone_main_result_cone_fundamental_theory_8 opaque_instance_construction (cone_main_implication_instance opaque_instance_construction)) (cone_ring_condition_transfer_cone_fundamental_theory_4 opaque_instance_construction) derivation_valuation_bound_holds_unconditionally
    (cone_main_result_cone_fundamental_theory_4 opaque_instance_construction) weighted_tree_extension (cone_main_result_cone_fundamental_theory_12 opaque_instance_construction) (cone_main_result_cone_fundamental_theory_10 opaque_instance_construction weighted_tree_extension) (opaque_growth_implies_opaque approximation_condition_for_constant)

theorem height_bounds_conjunction_unconditional : height_bounds_conjunction :=
  have lift : ∀ {G}, good_function_structure_probabilistic_independence_bounds G → Lift G (iterated_99_composition G) := fun h => ⟨h, h.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num)⟩
  ⟨computability_preservation_result _ multinomial_color_sum.1, lift_preserves_transcendence_height_bounds_2_2 main_inductive_step_unconditional (lift approximation_condition_for_constant) multinomial_color_sum.2.1,
    lift_preserves_transcendence_height_bounds_2_3 main_inductive_step_unconditional (lift approximation_condition_for_constant) multinomial_color_sum.2.2⟩

end bounded_height_framework.transcendence_height_bounds
