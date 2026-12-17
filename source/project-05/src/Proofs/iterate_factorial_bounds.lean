module
public import Proofs.resultant_height_bounds_6

@[expose] public section

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def n_times_n_plus_one (N : ℕ) : ℕ := (N + 1) * N

theorem n_le_n_times_n_plus_one (N : ℕ) : N ≤ n_times_n_plus_one N := by
  unfold n_times_n_plus_one
  nlinarith

theorem iterate_dominates_n (S N : ℕ) : N ≤ n_times_n_plus_one^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (n_le_n_times_n_plus_one N).trans (ih _)

theorem iterated_max_product_equals_iterate_of_n_times_n_plus_one (S N : ℕ) : iterated_max_product S N = n_times_n_plus_one^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [iterated_max_product, ih, Function.iterate_succ_apply]
    exact max_eq_right ((n_le_n_times_n_plus_one N).trans (iterate_dominates_n S _))

theorem iterate_mul_one_eq_pow_valuation_height_bounds_5 (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrec_exponentiation : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => iterate_mul_one_eq_pow_valuation_height_bounds_5 p.1 p.2

def factorial_step_pair (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem iterate_factorial_step (n : ℕ) : factorial_step_pair^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, factorial_step_pair, Nat.factorial_succ]

theorem nat_factorial_primrec : Primrec Nat.factorial := by
  have reduce_polynomial_identity_to_S : Primrec factorial_step_pair :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (factorial_step_pair^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (reduce_polynomial_identity_to_S.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [iterate_factorial_step]

theorem holds_witt_approximation_core_2 : primitive_recursive_bound := by
  refine ⟨?_, ?_, ?_⟩
  · have reduce_polynomial_identity_to_S : Primrec n_times_n_plus_one := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => n_times_n_plus_one^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (reduce_polynomial_identity_to_S.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (iterated_max_product_equals_iterate_of_n_times_n_plus_one p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => aux_t_expression p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrec_exponentiation.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => factorial_power_bound_conditional_valuation_agreement_relations a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (nat_factorial_primrec.comp hsum) (primrec_exponentiation.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
