module
public import Proofs.algebraic_independence_bounding_2

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding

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

private theorem computable_pairing_function {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} (hB : Computable B) (hs : Computable combined_degree_bound_bounded_height_framework) :
    Computable (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computable_partial_sum_algebraic_independence_bounding term).comp (add 1))

private theorem computable_iterate_of_computable_algebraic_independence_bounding (left_kernel_of_one_minus_eps : computability_preservation_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (iterated_99_composition^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact left_kernel_of_one_minus_eps _ (computable_iterate_of_computable_algebraic_independence_bounding left_kernel_of_one_minus_eps hG n)

theorem computable_goodness_implication_theorem : computable_tower_goodness_implication := by
  intro left_kernel_of_one_minus_eps B combined_degree_bound_bounded_height_framework hB hs cubic_diophantine_bound_for_helper_fn
  have he : Computable (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) :=
    computable_iterate_of_computable_algebraic_independence_bounding left_kernel_of_one_minus_eps (computable_pairing_function hB hs) 7
  exact ⟨he, iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework, shifted_bound_function_algebraic_independence_bounding (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework), he, he.comp Primrec.nat_add.to_comp,
    cubic_diophantine_bound_for_helper_fn.2.1⟩

end bounded_height_framework.V.algebraic_independence_bounding
