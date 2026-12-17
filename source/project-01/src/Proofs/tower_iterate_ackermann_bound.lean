import Proofs.iterated_ackermann_bound
import Proofs.fast_growing_iterate_bounds

namespace bounded_height_framework_2.recursive_bound_theorems.tower_double_exp_ackermann_bound
open bounded_height_framework_2.V.primcodable_structure

def shifted_n (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem monomial_product_derivation_bound : good_basis_data shifted_n := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem tower_iterate_ack_bound (i b : ℕ) : iterated_99_composition^[i] shifted_n b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (iterate_iterate_ack_bound (fun b => (Nat.le_add_right _ _).trans (tower_bound_bounded_by_iterated_ack4 b)) i b).trans
    (iterate_ack_bound_algebraic_independence_bounding _ 5 b)

end bounded_height_framework_2.recursive_bound_theorems.tower_double_exp_ackermann_bound
