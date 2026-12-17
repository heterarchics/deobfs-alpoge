import Proofs.multiplicative_seq_eval
import Proofs.valuation_monotone_lift
import Proofs.cone_system_ackermann_growth

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open V V.algebraic_independence_bounding divisor_data reduction_axioms

theorem opaque_iterated_composition_relation (iterate_pair_distinct : global_bound_from_system) (bounded_coefficient_condition : galois_correspondence_structure) : lift_chain_structure (iterated_99_composition^[13] (ack 4)^[5]) bounded_growth_bound := by
  have h := ackermann4_iterate5_property.iterate_pair_distinct 10
  have height := Cone.cone_ten_iterate_bound reduction_axioms.seq_elem Cone.seq_elem ackermann4_iterate5_property Cone.cone_bound_by_ack_iterate
    height_bound_roth_theorem.height_bound_specific_growth_height_bound_roth_theorem.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize iterated_99_composition^[10] (ack 4)^[5] = G at h height
  exact fun _ le => lift_preserves_valuation_base_change adelic_structure.main_result_140 bounded_coefficient_condition
    ⟨h.iterated_99_composition.iterated_99_composition, fun s => (h.iterated_99_composition.iterated_99_composition.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) s).trans (le s)⟩ (iterate_pair_distinct G h height)

theorem iterate_ack_bound_ack19 (s : ℕ) : iterated_99_composition^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (iterate_iterate_ack_bound (fun _ => le_rfl) 14 s).trans (iterate_ack_bound_algebraic_independence_bounding 18 5 s)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
