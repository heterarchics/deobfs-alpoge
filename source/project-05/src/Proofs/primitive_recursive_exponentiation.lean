module
public import Proofs.iterated_power_tower

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

private theorem nat_pow_is_primitive_recursive_equal_sums_powers_main : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem iterated_double_exponentiation (m n : ℕ) : diophantine_approximation_height_bounds.sub_fin_succ m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem computable_two_prop_holds : iterated_power_tower_computability := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (nat_pow_is_primitive_recursive_equal_sums_powers_main.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ diophantine_approximation_height_bounds.sub_fin_succ := h.of_eq fun p => (iterated_double_exponentiation p.1 p.2).symm
  exact h₂.to_comp

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
