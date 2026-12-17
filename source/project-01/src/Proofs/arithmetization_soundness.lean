import Proofs.expression_evaluation_nat
import Proofs.padic_computable_family_2

namespace number_field_discriminant_height_bounds.arithmetization_and_computable_predicates

theorem injective_arithmetization_and_computable_predicates {b t b' t' : ℕ} {e e' : good_structure_bilinear_form_shift_operator} (h : sum_elim_preserves_family b t e = sum_elim_preserves_family b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [sum_elim_preserves_family, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem getD_lt (b t : ℕ) (e : good_structure_bilinear_form_shift_operator) (i : ℕ) : e.1.getD i e.2 < sum_elim_preserves_family b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((computable_enumeration_algebraic_closure.getD_le_encode e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem universal_interpretation_exists : ∃ ι : ℕ → Ω, (∀ (s : expr_x) e, ι (sum_elim_preserves_family 0 s.arith_term_encode e) = s.eval (build_context_list ι e)) ∧
    ∀ (φ : arith_formula) e, (∃ x, φ.representable P O fun i => Nat.casesOn i x (build_context_list ι e)) →
      φ.representable P O fun i => Nat.casesOn i (ι (sum_elim_preserves_family 1 φ.arith_term_encode e)) (build_context_list ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := dependent_choice_sequence_exists (X := Ω) (fun n f =>
    if h : ∃ y : expr_x × good_structure_bilinear_form_shift_operator, n = sum_elim_preserves_family 0 y.1.arith_term_encode y.2 then h.choose.1.eval (build_context_list f h.choose.2) else
    if h : ∃ y : arith_formula × good_structure_bilinear_form_shift_operator, n = sum_elim_preserves_family 1 y.1.arith_term_encode y.2 then Classical.epsilon fun x =>
      h.choose.1.representable P O fun i => Nat.casesOn i x (build_context_list f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = sum_elim_preserves_family b t e → build_context_list f e = build_context_list g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ getD_lt b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : expr_x × good_structure_bilinear_form_shift_operator, sum_elim_preserves_family 0 s.arith_term_encode e = sum_elim_preserves_family 0 y.1.arith_term_encode y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := injective_arithmetization_and_computable_predicates h1.choose_spec
    rw [h, dif_pos h1, ← b, ← expr_x.injective_key_galois_stabilizer_arithmetic_3 a]
  · have h1 : ∃ y : arith_formula × good_structure_bilinear_form_shift_operator, sum_elim_preserves_family 1 φ.arith_term_encode e = sum_elim_preserves_family 1 y.1.arith_term_encode y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := injective_arithmetization_and_computable_predicates h1.choose_spec
    rw [h (sum_elim_preserves_family 1 φ.arith_term_encode e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (injective_arithmetization_and_computable_predicates h2).1, dif_pos h1, ← b,
      ← arith_formula.injective_key_galois_stabilizer_arithmetic_3 a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {embed_single_coord : ℕ → arith_formula} {φ : arith_formula} (h1 : ∀ n v, (embed_single_coord n).representable P O v)
    (h2 : ¬ φ.representable P O fun _ => 0) :
    ∃ τ, ∀ k, approx_def (fun n => (embed_single_coord n).arith_term_encode) φ.arith_term_encode k → truncation_cone_approximation τ k := by
  obtain ⟨ι, a, b⟩ := universal_interpretation_exists P O
  let τ : U → Prop := fun u => ∃ ψ : arith_formula, ψ.arith_term_encode = u.1 ∧ ψ.representable P O (build_context_list ι u.2)
  have t : ∀ (ψ : arith_formula) e, τ (ψ.arith_term_encode, e) ↔ ψ.representable P O (build_context_list ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => arith_formula.injective_key_galois_stabilizer_arithmetic_3 h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (fixes_low_vectors x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (int_term x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have a_le_t_minus_invR_times_J_with_Q : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have iterated_double_bound_ackermann_five : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have iterate_ack_four_le_ack_six : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, transition_invariant_iff.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [ring_axiom_rules, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      cons_cons_iff_x, nil_nil_iff_false, nil_singleton_iff, nil_two_iff, var_index_eq, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv, pair_zero_eq_eq, pair_one_eq_base, pair_two_eq_int, pair_three_eq_not, pair_four_eq_and, pair_five_eq_ex, pair_six_eq_bind, q, p, o, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [expression_eval_rules, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      cons_cons_iff_x, nil_nil_iff_false, nil_singleton_iff, nil_two_iff, var_index_eq, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv, pair_zero_eq_eq, pair_one_eq_base, pair_two_eq_int, pair_three_eq_not, pair_four_eq_and, pair_five_eq_ex, pair_six_eq_bind, q, p, o, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a, t,
      expr_x.eval, arith_formula.representable]
    simp [build_context_list]
  · simp only [quantifier_rules, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      cons_cons_iff_x, nil_nil_iff_false, nil_singleton_iff, nil_two_iff, var_index_eq, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv, pair_zero_eq_eq, pair_one_eq_base, pair_two_eq_int, pair_three_eq_not, pair_four_eq_and, pair_five_eq_ex, pair_six_eq_bind, t, arith_formula.representable, cons_nth_indexed_fun, map_getD_indexed_fun]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : build_context_list ι ([], Z) = fun _ => 0 := funext fun _ => iterated_double_bound_ackermann_five
    rwa [t, this] at h

end number_field_discriminant_height_bounds.arithmetization_and_computable_predicates
