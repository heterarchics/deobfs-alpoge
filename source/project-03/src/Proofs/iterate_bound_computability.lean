module
public import Proofs.iterated_growth_bounds

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds
variable {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) {i k l n b x : ℕ}
include h

theorem iterate_bound_monotone_fast_growing_iterate_bounds_3 (hx : x ≤ algebraic_independence_bounding.iterated_99_composition^[k] G b) (exists_compatible_beta : k ≤ l) : x ≤ algebraic_independence_bounding.iterated_99_composition^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le exists_compatible_beta
  exact hx.trans (h.iterate_f_omega_monotone k j b)

theorem iterate_composition_bound_fast_growing_iterate_bounds_3 (exists_compatible_beta : k ≤ l) (hx : x ≤ algebraic_independence_bounding.iterated_99_composition^[k] G ((algebraic_independence_bounding.iterated_99_composition^[l] G)^[i] b)) : x ≤ (algebraic_independence_bounding.iterated_99_composition^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.iterate_bound_monotone_fast_growing_iterate_bounds_3 hx exists_compatible_beta

theorem bounded_iterate_implies_one_step (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ algebraic_independence_bounding.iterated_99_composition G b :=
  hx.trans (h.iterate_le_bounded_iterate (hn.trans (h.up (h.billion_le_triple_iterate b) (by norm_num))))

theorem bounded_composite_iterate_bound (hn : n ≤ 10 ^ 9) (hx : x ≤ (algebraic_independence_bounding.iterated_99_composition^[k] G)^[n] b) : x ≤ algebraic_independence_bounding.iterated_99_composition^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.iterate_f_omega_is_fast_growing k).bounded_iterate_implies_one_step hn hx

theorem base_bound_implies_iterate_bound (k : ℕ) (hx : x ≤ b) : x ≤ algebraic_independence_bounding.iterated_99_composition^[k] G b := hx.trans ((h.iterate_f_omega_is_fast_growing k).lower_tail_sup b).le

end bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem computable_one_step {G : ℕ → ℕ} (hG : Computable G) : Computable (iterated_99_composition G) := by
  have is_match_at : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact is_match_at (is_match_at (Computable.const 99) Computable.id) Computable.id

theorem computable_k_iterate {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (iterated_99_composition^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computable_one_step ih

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
