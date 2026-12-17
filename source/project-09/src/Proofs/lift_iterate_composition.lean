module
public import Proofs.iterate_height_bound_convergence
public import Proofs.degree_height_monotonicity
public import Proofs.degree_valuation_monotonicity
public import Proofs.algebraic_independence_lift_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace lift_iterate_dominance

theorem lift_iterate_consecutive {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) : Lift (iterated_99_composition^[i] G) (iterated_99_composition^[i + 1] G) := by
  refine ⟨hG.iterate_f_omega_is_fast_growing i, fun b => ?_⟩
  have h : (iterated_99_composition^[i] G)^[99] b ≤ iterated_99_composition (iterated_99_composition^[i] G) b := by
    simpa using (hG.iterate_f_omega_is_fast_growing i).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' iterated_99_composition i G]
  exact h

theorem lift_iterate_dominated {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) (h : ∀ b, iterated_99_composition^[i + 1] G b ≤ G' b) :
    Lift (iterated_99_composition^[i] G) G' :=
  ⟨hG.iterate_f_omega_is_fast_growing i, fun b => ((lift_iterate_consecutive hG i).2 b).trans (h b)⟩

end lift_iterate_dominance

open lift_iterate_dominance in
theorem lift_composition_main (size : iterate3_reaches_all_properties_conjunction) (all : iterate7_reaches_all_height_bounds_conjunction) : lift_iterate_dominance := by
  intro G hG hC G' hG'
  have hS : ∀ i, bounded_complexity_framework.entropy_admissibility (iterated_99_composition^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.iterate_f_omega_monotone 3 i b
  have hQ : height_bound_from_witness (iterated_99_composition^[6] G) := lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (lift_iterate_consecutive hG 5)
  have hR : Field.field_height_bound_field_extension_transfer (iterated_99_composition^[7] G) :=
    Field.field_prop_lift_preserves_height_bound _ _ (lift_iterate_consecutive hG 6) (hS 3) hQ
  exact height_bound_implication_chain.implication_chain_step_twelve _ _ (lift_iterate_dominated hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
