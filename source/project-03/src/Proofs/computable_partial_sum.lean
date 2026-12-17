import Proofs.algebraic_independence_bounding_2
import Proofs.bounded_height_growth
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

private theorem computable_partial_sum_algebraic_independence_bounding {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem tower_bound_function_computable : Computable (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework) := by
  have hB : Computable E.e_base_sequence := E.weak_weight_structure.alias_computability_combined_function.2 _ _ E.pair_correlation_complexity.computability_diagonal_complexity E.weak_weight_structure.alias_computability_combined_function.1
  have hs : Computable combined_degree_bound_bounded_height_framework := E.weak_weight_structure.computability_of_combined_degree_bound_holds E.weak_weight_structure.primrec2_pow_primitive_recursive_computability_2 E.weak_weight_structure.primcodable_arithmetic_closure_proof
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.e_base_sequence (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computable_partial_sum_algebraic_independence_bounding term).comp (add 1))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
