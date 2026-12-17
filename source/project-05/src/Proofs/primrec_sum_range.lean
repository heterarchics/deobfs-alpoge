module
public import Proofs.degree_bound_primitives

@[expose] public section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

namespace primrec2_sum_range

theorem primrec2_sum_range_2 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have reduce_polynomial_identity_to_S : Primrec₂ fun (δ : ℕ) (p : ℕ × ℕ) => p.2 + B δ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hB.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.const 0) reduce_polynomial_identity_to_S
  refine hrec.of_eq fun δ n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end primrec2_sum_range

open primrec2_sum_range in
theorem primrec2_sum_range_instance : primrec2_sum_range := by
  intro B hB
  have hS := primrec2_sum_range_2 hB
  have h : Primrec₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3))
      (hS.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact h.of_eq fun δ d => rfl

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main
