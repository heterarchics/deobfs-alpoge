import Proofs.arithmetization_soundness

namespace number_field_discriminant_height_bounds.arithmetization_and_computable_predicates

set_option linter.unusedSimpArgs false in
theorem is_adic_complete_span_p {embed_single_coord : ℕ → arith_formula} {φ : arith_formula} {τ : U → Prop}
    (h : ∀ k, approx_def (fun n => (embed_single_coord n).arith_term_encode) φ.arith_term_encode k → truncation_cone_approximation τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (embed_single_coord n).representable P O v) ∧
      ¬ φ.representable P O fun _ => 0 := by
  have : Nonempty expr_x := ⟨.nat 0⟩
  have : Nonempty arith_formula := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := transition_invariant_iff.1 h
  simp only [ring_axiom_rules, expression_eval_rules, quantifier_rules, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      cons_cons_iff_x, nil_nil_iff_false, nil_singleton_iff, nil_two_iff, var_index_eq, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg, pair_five_eq_inv, pair_zero_eq_eq, pair_one_eq_base, pair_two_eq_int, pair_three_eq_not, pair_four_eq_and, pair_five_eq_ex, pair_six_eq_bind, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, phi_preserves_sum_condition, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_104, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, h_aux_result_6, h_remaining_17⟩ := h1
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, roundtrip, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance⟩ := h2
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, phi_preserves_sum_condition _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => matrix_divisibility_implies_subspace_preservation _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => four_element_fin_vector _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (real_inequality_convexity a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (zmod4_eval_ring_hom a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (etale_lifting_2 a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (invariant_poly_extension a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (valuation_growth_bound a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 jacobian_wronskian_descent)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (h_aux_result_6 a b c))
    ⟨ι Z, ι E, fun h => h_remaining_17 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (sum_elim_preserves_family 0 (expr_x.nat n).arith_term_encode e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (bound_on_bind_one_pow_height_bound_parameters n e)
  have ht : ∀ (s : expr_x) e, ι (sum_elim_preserves_family 0 s.arith_term_encode e) = s.eval (build_context_list ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [expr_x.eval, ← ha, ← hb]
      exact (q _ _).2 (symplectic_action_implies_matrix_en a b e)
    | mul a b ha hb =>
      rw [expr_x.eval, ← ha, ← hb]
      exact (q _ _).2 (height_decrease_and_nor_bound_conclusion a b e)
    | neg a ha =>
      rw [expr_x.eval, ← ha]
      exact (q _ _).2 (relation_implies_algebraicity_lie_lattice_entry_bounds a e)
    | inv a ha =>
      rw [expr_x.eval, ← ha]
      exact (q _ _).2 (roundtrip a e)
  let P : Set Ω := ι '' {x | τ (fixes_low_vectors x)}
  let O : Set Ω := ι '' {x | τ (int_term x)}
  have p : ∀ x, ι x ∈ P ↔ τ (fixes_low_vectors x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => shifted_cl_index y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (int_term x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => main_result_104 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : arith_formula) e, τ (ψ.arith_term_encode, e) ↔ ψ.representable P O (build_context_list ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [arith_formula.representable, ← ht, ← ht, q]
      exact ⟨box_power a b e, box_scalar_multiple a b e⟩
    | base a =>
      intro e
      rw [arith_formula.representable, ← ht, p]
      exact ⟨card_le_two_pow_threshold a e, complex_expression_le_bound a e⟩
    | int a =>
      intro e
      rw [arith_formula.representable, ← ht, o]
      exact ⟨bound_le_two_pow_threshold a e, poly_struct_invariance a e⟩
    | not a ha =>
      intro e
      rw [arith_formula.representable, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [arith_formula.representable, ← ha, ← hb]
      exact ⟨fun h => ⟨eta2_over_eta3_cubed a b e h, analytic_zeta_polynomial_dependence_result a b e h⟩, fun h => integer_null_vector_existence_result a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, cons_nth_indexed_fun ι _ e ▸ (ha _).1 (main_hypotheses_implication_lie_lattice_entry_bounds a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact auxiliary_lie_divisor_coefficient_bound a x e ((ha (x :: e.1, e.2)).2 (cons_nth_indexed_fun ι x e ▸ hx))
    | multi_poly_index_map l a ha =>
      intro e
      rw [arith_formula.representable, ← map_getD_indexed_fun, ← ha]
      exact ⟨secondary_hypotheses_implication a l e, esymm_small_valuation_identity_gaussian_sum_period_domain a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (predicate_invariant_on_initial_segment _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((embed_single_coord n).arith_term_encode + 1)).map u, 0)))
  rw [build_context_list, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {embed_single_coord : ℕ × ℕ → arith_formula} (h : Computable fun x => (embed_single_coord x).arith_term_encode) :
    REPred fun x : ℕ × ℕ => ∃ φ : arith_formula, φ.arith_term_encode = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (embed_single_coord (x.1, n)).representable P O v) → φ.representable P O fun _ => 0 := by
  refine (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 computable_pred_exists_formula_with_index Computable.snd).to_re (non_covering_is_repred
    (C := fun x : ℕ × ℕ => approx_def (fun n => (embed_single_coord (x.1, n)).arith_term_encode) x.2) (transition_is_repred h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := is_adic_complete_span_p h2
    exact h4 (h1 Ω P O h3)

end number_field_discriminant_height_bounds.arithmetization_and_computable_predicates

namespace number_field_discriminant_height_bounds

theorem computable_pred_exists_formula : ComputablePred fun c : ℕ => ∃ φ : arith_formula, φ.arith_term_encode = c := by
  exact arithmetization_and_computable_predicates.computable_pred_exists_formula_with_index

theorem formula_code_injective : Function.Injective arith_formula.arith_term_encode := by
  exact fun _ _ => arith_formula.injective_key_galois_stabilizer_arithmetic_3

theorem valid_representer_dup {embed_single_coord : ℕ × ℕ → arith_formula} (h : Computable fun x => (embed_single_coord x).arith_term_encode) :
    REPred fun x : ℕ × ℕ => ∃ φ : arith_formula, φ.arith_term_encode = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (embed_single_coord (x.1, n)).representable P O v) → φ.representable P O fun _ => 0 := by
  exact arithmetization_and_computable_predicates.valid h

end number_field_discriminant_height_bounds
