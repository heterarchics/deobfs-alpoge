import Proofs.countable_compactness_encoding

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.mv_poly_degree_monotonicity

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem congr_arith_definability_transfer_2 {R S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) (e : ∀ a x, S a x ↔ R a x) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem congr_arith_definability_transfer_3 {R S : α → (ℕ → ℂ) → Prop} (h : bi_arithmetically_definable R) (e : ∀ a x, S a x ↔ R a x) :
    bi_arithmetically_definable S :=
  ⟨congr_arith_definability_transfer_2 h.1 e, congr_arith_definability_transfer_2 h.2 fun a x => not_congr (e a x)⟩

theorem C_mul_X0_pow_X1_pow_eq_monomial {φ ψ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) (e : ∀ a x, ψ a x = φ a x) : binary_tree ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem composition_preserves_relation_arithmetically_definable_preservation (T : hypotheses) {R : β → (ℕ → ℂ) → Prop} (h : bi_arithmetically_definable R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (frame_derivative_formula : Computable v) :
    bi_arithmetically_definable fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.arith_def_axioms.comp h.1 hf frame_derivative_formula, T.arith_def_axioms.comp h.2 hf frame_derivative_formula⟩

theorem zero_2 (T : hypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : binary_tree φ) : bi_arithmetically_definable fun a x => φ a x = 0 :=
  congr_arith_definability_transfer_3 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem computable_val_is (T : hypotheses) {c : α → signed_nat_list} (hc : Computable c) : binary_tree fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem computable_shift_is (T : hypotheses) {c : α → signed_nat_list} (hc : Computable c) :
    binary_tree fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def is_rational_over (q : List signed_nat_list × signed_nat_list) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem zero_set_condition_is_relation (T : hypotheses) : bi_arithmetically_definable fun (q : List signed_nat_list × signed_nat_list) x => is_rational_over q x := by
  have h0 : bi_arithmetically_definable fun (p : (List signed_nat_list × signed_nat_list) × signed_nat_list) x => p.2.val x = 0 :=
    zero_2 T (computable_val_is T Computable.snd)
  have h1 := (T.term.h_param_thm h0 (l := fun q : List signed_nat_list × signed_nat_list => q.1) Computable.fst).1
  have h2 := T.term.not (zero_2 T (computable_val_is T (c := fun q : List signed_nat_list × signed_nat_list => q.2) Computable.snd))
  exact congr_arith_definability_transfer_3 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev involution_structure : Type := List signed_nat_list × List signed_nat_list × List signed_nat_list × signed_nat_list × ℕ

abbrev main_conjunction_structure : Type := List signed_nat_list × signed_nat_list

abbrev step_case : Type := List involution_structure × List main_conjunction_structure

theorem first_projection_computable : Computable fun p : involution_structure => p.1 := Computable.fst
theorem computable_snd_fst_projection : Computable fun p : involution_structure => p.2.1 := Computable.fst.comp Computable.snd
theorem computable_snd_snd_fst_projection : Computable fun p : involution_structure => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_snd_snd_snd_fst_projection : Computable fun p : involution_structure => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_snd_snd_snd_snd_projection : Computable fun p : involution_structure => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def eval_polynomial_at_z (p : involution_structure) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def poly_degree_bound_structure (p : involution_structure) (z : ℕ → ℂ) : ℕ → ℂ :=
  matrix_patch (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def axiomatic_witness_structure (E : α → List signed_nat_list) (q : α × involution_structure) (z : ℕ → ℂ) : Prop :=
  is_rational_over (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ eval_polynomial_at_z q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (poly_degree_bound_structure q.2 z) ≠ 0

theorem is_computable_arithmetically_definable_preservation_2 (T : hypotheses) : binary_tree fun (p : involution_structure) z => eval_polynomial_at_z p z := by
  have hθ : binary_tree fun (_ : involution_structure) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have h_theta_2 : binary_tree fun (_ : involution_structure × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : binary_tree fun (pi : involution_structure × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (computable_shift_is T ((Primrec.list_getD []).to_comp.comp (computable_snd_fst_projection.comp Computable.fst) Computable.snd))
      (T.term.pow h_theta_2 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : involution_structure => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computable_snd_snd_snd_snd_projection))
  exact T.term.add (T.term.mul (computable_shift_is T computable_snd_snd_snd_fst_projection) (T.term.pow hθ (Computable.succ.comp computable_snd_snd_snd_snd_projection))) hsum

theorem is_computable_arithmetically_definable_preservation_3 (T : hypotheses) : binary_tree fun (pj : involution_structure × ℕ) z => poly_degree_bound_structure pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : involution_structure × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : binary_tree fun (pj : involution_structure × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : binary_tree fun (pj : involution_structure × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (computable_val_is T ((Primrec.list_getD []).to_comp.comp (computable_snd_snd_fst_projection.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (computable_shift_is T (computable_snd_snd_snd_fst_projection.comp Computable.fst))
  exact C_mul_X0_pow_X1_pow_eq_monomial (T.term.ite hb hA hB) fun pj z => rfl

theorem is_good_pair_is_computable (T : hypotheses) {E : α → List signed_nat_list} (hE : Computable E) :
    arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : α × involution_structure) z => axiomatic_witness_structure E q z := by
  have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : α × involution_structure) (z : ℕ → ℂ) => is_rational_over (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.arith_def_axioms.comp (zero_set_condition_is_relation T).1 (f := fun q : α × involution_structure => (q.2.1, q.2.2.2.2.1))
      ((first_projection_computable.comp Computable.snd).pair (computable_snd_snd_snd_fst_projection.comp Computable.snd))
      (v := fun adjusted_quadratic_form : (α × involution_structure) × ℕ => adjusted_quadratic_form.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : α × involution_structure) (z : ℕ → ℂ) => eval_polynomial_at_z q.2 z = 0 :=
    (zero_2 T (T.term.comp (is_computable_arithmetically_definable_preservation_2 T) (f := fun q : α × involution_structure => q.2) Computable.snd
      (v := fun adjusted_quadratic_form : (α × involution_structure) × ℕ => adjusted_quadratic_form.2) Computable.snd)).1
  have frame_derivative_formula : binary_tree fun (qc : (α × involution_structure) × signed_nat_list) (z : ℕ → ℂ) => qc.2.val (poly_degree_bound_structure qc.1.2 z) :=
    T.term.val (c := fun qc : (α × involution_structure) × signed_nat_list => qc.2) Computable.snd
      (φ := fun (z_tuple : ((α × involution_structure) × signed_nat_list) × ℕ) z => poly_degree_bound_structure z_tuple.1.1.2 z z_tuple.2)
      (T.term.comp (is_computable_arithmetically_definable_preservation_3 T) (f := fun z_tuple : ((α × involution_structure) × signed_nat_list) × ℕ => (z_tuple.1.1.2, z_tuple.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × involution_structure) × signed_nat_list) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : α × involution_structure) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (poly_degree_bound_structure q.2 z) ≠ 0 :=
    T.arith_def_axioms.any (R := fun (qc : (α × involution_structure) × signed_nat_list) z => qc.2.val (poly_degree_bound_structure qc.1.2 z) ≠ 0)
      (T.term.not (zero_2 T frame_derivative_formula)).1 (hE.comp Computable.fst)
  exact congr_arith_definability_transfer_2 (T.arith_def_axioms.and h1 (T.arith_def_axioms.and h2 h3)) fun q z => Iff.rfl

theorem cons_tail_eq_self (z : ℕ → ℂ) : cons_nat (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem list_range_map_sum_eq_finset_sum_arithmetically_definable_preservation (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem exists_root_of_nonzero_leading_coeff (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have total_coeff_degree : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root total_coeff_degree
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [list_range_map_sum_eq_finset_sum_arithmetically_definable_preservation, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end bounded_height_framework.algebraic_independence_bounding.mv_poly_degree_monotonicity
