import Mathlib
import Proofs.monomial_span_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.monomial_eval_cardinality_lemma

theorem base_b_representation_unique (b : ℕ) : ∀ (n : ℕ) (β β' : Fin n → ℕ), (∀ j, β j < b) → (∀ j, β' j < b) →
    ∑ j, β j * b ^ (j : ℕ) = ∑ j, β' j * b ^ (j : ℕ) → β = β' := by
  intro n
  induction n with
  | zero => intro β β' _ _ _; funext j; exact j.elim0
  | succ n ih =>
    intro β β' hβ hβ' h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hβ 0)
    have key : ∀ γ : Fin (n + 1) → ℕ, ∑ j, γ j * b ^ (j : ℕ) =
        γ 0 + b * ∑ i : Fin n, γ i.succ * b ^ (i : ℕ) := by
      intro γ
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [key, key] at h
    have h0 : β 0 = β' 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hβ' 0)] using this
    have h_prod_bound : ∑ i : Fin n, β i.succ * b ^ (i : ℕ) = ∑ i : Fin n, β' i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have := ih (fun i => β i.succ) (fun i => β' i.succ) (fun i => hβ _) (fun i => hβ' _) h_prod_bound
    funext j
    exact Fin.cases h0 (fun i => congrFun this i) j

end abc_analytic_foundation.H.monomial_eval_cardinality_lemma

namespace abc_analytic_foundation.H

theorem omega_injectivity_instance : omega_injectivity := fun δ β β' h h' e =>
  monomial_eval_cardinality_lemma.base_b_representation_unique (δ + 1) 8 β β' (fun j => Nat.lt_succ_of_le (h j))
    (fun j => Nat.lt_succ_of_le (h' j)) e

end abc_analytic_foundation.H
