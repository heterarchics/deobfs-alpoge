import Proofs.valuation_submodule_constructions
import Proofs.ex_sequence_recurrence
set_option autoImplicit false
namespace transcendence_main_conjectures.exponential_sequence_bounds.C
theorem mono {v : Prop} {n B B' : ℕ} (h : transcendence_main_conjectures.C.bounded_witt_vector_condition v n B) (l : B ≤ B') : transcendence_main_conjectures.C.bounded_witt_vector_condition v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (unique_derivation_extension_module_membership_psi_bounds : transcendence_main_conjectures.C.inductive_bound_propagation_valuation_submodule_constructions) (witt_vector_independence_transfer : transcendence_main_conjectures.C.witt_vector_independence) : transcendence_main_conjectures.C.tower_exponential_bound_valuation_submodule_constructions := fun n => mono (ite_one_zero (fun n b m z h => witt_vector_independence_transfer _ _ (unique_derivation_extension_module_membership_psi_bounds n b m z h)) n) (ex_upper_bound_probabilistic_independence_bounds_2 n)
end transcendence_main_conjectures.exponential_sequence_bounds.C
