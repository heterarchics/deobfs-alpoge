module
public import Proofs.height_bound_degree_split
public import Mathlib.Computability.Partrec

@[expose] public section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

theorem computable_iterate_derivations_and_power_series_independence (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.computability_preservation_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact left_kernel_of_one_minus_eps _ ih

theorem computable_two_argument {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) :=
  hG.comp Primrec.nat_add.to_comp

end valuation_height_bounds_3.derivations_and_power_series_independence
