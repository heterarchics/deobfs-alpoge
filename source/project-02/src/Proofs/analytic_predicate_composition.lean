import Proofs.diophantine_approximation_conditions
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem analytic_pred_congr {R S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (e : ∀ a x, S a x ↔ R a x) : arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem ergodic_avg_column_scale_inv {R S : α → (ℕ → ℂ) → Prop} (h : bi_arithmetically_definable R) (e : ∀ a x, S a x ↔ R a x) :
    bi_arithmetically_definable S :=
  ⟨analytic_pred_congr h.1 e, analytic_pred_congr h.2 fun a x => not_congr (e a x)⟩

theorem analytic_fun_congr {φ ψ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) (e : ∀ a x, ψ a x = φ a x) : binary_tree ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem analytic_pred_implies_computable_pred (C : algebraic_independence_bounding.computable_negation_closure) {R : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) : bi_arithmetically_definable R :=
  ⟨h, C α R h⟩

theorem analytic_pred_composition (T : hypotheses) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (frame_derivative_formula : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : arithmetically_definable_computable_polynomial_axioms_and_schanuel S :=
  analytic_pred_congr (T.arith_def_axioms.comp h hf frame_derivative_formula) e

@[simp] theorem interleave_even_index_polynomial_index_transformations (x y : ℕ → ℂ) (i : ℕ) : matrix_patch x y (2 * i) = x i := by
  simp [matrix_patch]

@[simp] theorem interleave_odd_index_equals_y (x y : ℕ → ℂ) (i : ℕ) : matrix_patch x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [matrix_patch, this, Nat.add_mod]

@[simp] theorem interleave_zero (x y : ℕ → ℂ) : matrix_patch x y 0 = x 0 := interleave_even_index_polynomial_index_transformations x y 0

@[simp] theorem interleave_one (x y : ℕ → ℂ) : matrix_patch x y 1 = y 0 := interleave_odd_index_equals_y x y 0

theorem interleave_deinterleave_inv (w : ℕ → ℂ) : matrix_patch (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem exists_via_sequence_head {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem analytic_pred_exists_interleave (T : hypotheses) {R : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ y, R a (matrix_patch x y) :=
  T.arith_def_axioms.ex (R := fun a x y => R a (matrix_patch x y)) (analytic_pred_congr h fun a z => by rw [interleave_deinterleave_inv])

theorem analytic_pred_list_eval : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (E : List signed_nat_list) x => satisfiable_by_interleave E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem analytic_fun_zero (T : hypotheses) : binary_tree fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  analytic_fun_congr (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem const_one_is_primitive_recursive (T : hypotheses) : binary_tree fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  analytic_fun_congr (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem nat_valued_func_is_primitive_recursive (T : hypotheses) {n : α → ℕ} (hn : Computable n) : binary_tree fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  analytic_fun_congr (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (const_one_is_primitive_recursive T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem inverse_of_primitive_recursive (T : hypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) : binary_tree fun a x => (φ a x)⁻¹ :=
  analytic_fun_congr (T.term.div (const_one_is_primitive_recursive T) h) fun _ _ => by simp

theorem zero_set_of_primitive_recursive (T : hypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) : bi_arithmetically_definable fun a x => φ a x = 0 :=
  T.term.eq h (analytic_fun_zero T)

theorem discriminant_quantities_nonzero (T : hypotheses) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) (h' : binary_tree ψ) :
    bi_arithmetically_definable fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem valuation_bound_filtration (T : hypotheses) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : bi_arithmetically_definable R) (hn : Computable n) :
    bi_arithmetically_definable fun a x => ∀ i ≤ n a, R (a, i) x :=
  ergodic_avg_column_scale_inv (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem shift_sequence_zero {R : Type} (a : R) (x : ℕ → R) : cons_nat a x 0 = a := rfl

@[simp] theorem shift_sequence_succ {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : cons_nat a x (i + 1) = x i := rfl

theorem cons_eq_ite {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : cons_nat a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [cons_nat]

theorem nat_eq_zero_is_primrec_pred : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem cons_one_is_primitive_recursive (T : hypotheses) : binary_tree fun (k : ℕ) x => cons_nat 1 x k :=
  analytic_fun_congr (T.term.ite nat_eq_zero_is_primrec_pred.computablePred (const_one_is_primitive_recursive T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => cons_eq_ite 1 x k

theorem iterate_is_primitive_recursive (T : hypotheses) : binary_tree fun (p : ℕ × ℕ) x => algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps p.1 x p.2 :=
  analytic_fun_congr (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (analytic_fun_zero T)) fun _ _ => rfl

theorem iterate_cons_is_primitive_recursive (T : hypotheses) : binary_tree fun (p : ℕ × ℕ) x => cons_nat 1 (algebraic_independence_bounding.step_indicator_diff_orthogonal_pair_lattice_steps p.1 x) p.2 :=
  analytic_fun_congr (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (nat_eq_zero_is_primrec_pred.comp Primrec.snd).computablePred
    (const_one_is_primitive_recursive T) (T.term.comp (iterate_is_primitive_recursive T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => cons_eq_ite 1 _ p.2

def enumerable_decode_list (N : ℕ) : List signed_nat_list := (List.range (N + 1)).filterMap (decode₂ signed_nat_list)

theorem mem_enumerable_decode_list_iff {N : ℕ} {q : signed_nat_list} : q ∈ enumerable_decode_list N ↔ encode q ≤ N := by
  rw [enumerable_decode_list, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem enumerable_decode_list_is_computable : Computable enumerable_decode_list :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem computable_iteration_composition (T : hypotheses) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : binary_tree y) (hz : binary_tree z) :
    bi_arithmetically_definable fun a x => algebraic_independence_bounding.step_case (N a) (y a x) fun u => z (a, u) x := by
  have hy' : binary_tree fun (b : (α × ℕ) × signed_nat_list) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × signed_nat_list => b.1.1) (v := fun p : ((α × ℕ) × signed_nat_list) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : binary_tree fun (b : (α × ℕ) × signed_nat_list) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (nat_valued_func_is_primitive_recursive T (n := fun b : (α × ℕ) × signed_nat_list => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : binary_tree fun (q : ((α × ℕ) × signed_nat_list) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × signed_nat_list) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × signed_nat_list) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : binary_tree fun (q : ((α × ℕ) × signed_nat_list) × ℕ) x => cons_nat (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × signed_nat_list) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × signed_nat_list) × ℕ) x => z (q.1.1.1, q.2) x) (inverse_of_primitive_recursive T hy') hz'
  have hr : binary_tree fun (b : (α × ℕ) × signed_nat_list) x => b.2.val (cons_nat (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × signed_nat_list => b.2) Computable.snd hc
  have hq := (T.term.h_param_thm (l := fun a' : α × ℕ => enumerable_decode_list (N a'.1)) (T.term.eq hl hr)
    (enumerable_decode_list_is_computable.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine ergodic_avg_column_scale_inv hm fun a x => ?_
  simp only [algebraic_independence_bounding.step_case, Nat.lt_succ_iff, mem_enumerable_decode_list_iff]

end bounded_height_framework.algebraic_independence_bounding.diophantine_approximation_definability
