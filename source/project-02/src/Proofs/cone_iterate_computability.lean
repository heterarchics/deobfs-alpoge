import Proofs.cone_iterate_frames
import Proofs.cone_fundamental_theorem
import Proofs.main_bundle
import Proofs.convergent_sequence_bounds
import Proofs.computable_iterated_composition

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

theorem cone_iter20_eq_iter10 : (iterated_99_composition^[20] fun b => ack (4 * b + 21) (b + 5)) = iterated_99_composition^[10] iterated_ackermann_composition := by
  rw [iterated_ackermann_composition, ← Function.iterate_add_apply]

theorem cone_iter20_satisfies_property : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [cone_iter20_eq_iter10]
  exact def_convergent_sequence_b_holds.1.iterate_pair_distinct 10

theorem cone_iter20_computable : Computable (iterated_99_composition^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (iterated_99_composition^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computability_preservation_result _ ih
  rw [cone_iter20_eq_iter10]
  exact all _ def_convergent_sequence_b_holds.2.1 10

theorem cone_iter20_bounded : lift_chain_structure (iterated_99_composition^[20] fun b => ack (4 * b + 21) (b + 5)) cone_system_growth_condition := by
  rw [cone_iter20_eq_iter10]
  exact cone_ten_iterate_bound reduction_axioms.seq_elem seq_elem def_convergent_sequence_b_holds.1 (fun _ => le_rfl)
    (def_convergent_sequence_b_holds.2.2 _ fun _ => le_rfl).all.1

end bounded_height_framework.height_bound_conjectures_2.Cone
