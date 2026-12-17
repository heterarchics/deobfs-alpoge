import Proofs.countable_compactness_encoding

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.arith_definability_transfer

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

variable {α : Type} [Primcodable α]

theorem congr_arith_definability_transfer_2 {R S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (e : ∀ a x, S a x ↔ R a x) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem congr_arith_definability_transfer_3 {R S : α → (ℕ → ℂ) → Prop} (h : bi_arithmetically_definable R) (e : ∀ a x, S a x ↔ R a x) :
    bi_arithmetically_definable S :=
  ⟨congr_arith_definability_transfer_2 h.1 e, congr_arith_definability_transfer_2 h.2 fun a x => not_congr (e a x)⟩

theorem zero_2 (T : hypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) : bi_arithmetically_definable fun a x => φ a x = 0 :=
  congr_arith_definability_transfer_3 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem computable_val_is (T : hypotheses) {c : α → signed_nat_list} (hc : Computable c) : binary_tree fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem computable_shift_is (T : hypotheses) {c : α → signed_nat_list} (hc : Computable c) :
    binary_tree fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem cons_tail_eq_self (z : ℕ → ℂ) : cons_nat (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem exists_cons_x (T : hypotheses) {B : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel B) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ t, B a (cons_nat t x) := by
  have frame_derivative_formula : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.arith_def_axioms.comp h Computable.id frame_derivative_formula
  have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a (z : ℕ → ℂ) => B a (cons_nat (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine congr_arith_definability_transfer_2 h1 fun a z => ?_
    have e : (cons_nat (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact congr_arith_definability_transfer_2 (T.arith_def_axioms.ex (R := fun a x y => B a (cons_nat (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def pair_branch_condition (b : List signed_nat_list × signed_nat_list) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (cons_nat t x) ≠ 0) ∧ ((∀ t, satisfiable_by_interleave b.1 (cons_nat t x) → b.2.val (cons_nat t x) = 0) ∨
    ∀ t, ¬satisfiable_by_interleave b.1 (cons_nat t x) → b.2.val (cons_nat t x) = 0)

theorem pair_branch_is (T : hypotheses) (hC : computable_negation_closure) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : List signed_nat_list × signed_nat_list) x => pair_branch_condition b x := by
  have h_approx_cond_2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : List signed_nat_list × signed_nat_list) (u : ℕ → ℂ) => satisfiable_by_interleave b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have kernel_nonzero : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (b : List signed_nat_list × signed_nat_list) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (zero_2 T (computable_val_is T Computable.snd)).2
  have d1 := exists_cons_x T kernel_nonzero
  have d2 := hC _ _ (exists_cons_x T (T.arith_def_axioms.and h_approx_cond_2 kernel_nonzero))
  have d3 := hC _ _ (exists_cons_x T (T.arith_def_axioms.and (hC _ _ h_approx_cond_2) kernel_nonzero))
  refine congr_arith_definability_transfer_2 (T.arith_def_axioms.and d1 (T.arith_def_axioms.or d2 d3)) fun b x => ?_
  simp only [pair_branch_condition, ne_eq, not_exists, not_and, not_not]

end bounded_height_framework.algebraic_independence_bounding.arith_definability_transfer
