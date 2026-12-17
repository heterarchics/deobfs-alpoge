import Proofs.fast_growing_iterate_bounds
import Proofs.field_extension_transfer
import Proofs.height_bound_system
import Proofs.teichmuller_lift_construction

section

namespace bounded_height_framework.V.algebraic_independence_bounding
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem lift_chain_structure.at {i : ℕ} (h : lift_chain_structure G^[99 ^ i] P) (hG : good_function_structure_probabilistic_independence_bounds G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.power_bound_U_sixty hij)

theorem lift_chain_structure.next {i : ℕ} (h : lift_chain_structure G^[99 ^ i] P) (hG : good_function_structure_probabilistic_independence_bounds G) (hi : i ≤ 99 := by norm_num) :
    lift_chain_structure (iterated_99_composition G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.pow_99_iterate_bounded_by_f_omega hi b).trans (h' b)

end bounded_height_framework.V.algebraic_independence_bounding
