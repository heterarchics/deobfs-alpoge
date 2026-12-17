import Proofs.list_append_stream_lookup_2

namespace number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure

open prime_ideal_containment_set

theorem eval_agrees_on_prefix {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : expr_x) :
    (∀ i ≤ t.arith_term_encode, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [expr_x.eval, expr_x.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [expr_x.eval, expr_x.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [expr_x.eval, expr_x.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [expr_x.eval, expr_x.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem getD_le_encode (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem padic_equiv_on_prefix {p : ℕ} [Fact p.Prime] (φ : arith_formula) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.arith_term_encode, v i = w i) → (φ.truncation_cone_approximation p v ↔ φ.truncation_cone_approximation p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [arith_formula.truncation_cone_approximation, arith_formula.truncation_cone_approximation, eval_agrees_on_prefix a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      eval_agrees_on_prefix b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [arith_formula.truncation_cone_approximation, arith_formula.truncation_cone_approximation, eval_agrees_on_prefix a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [arith_formula.truncation_cone_approximation, arith_formula.truncation_cone_approximation, eval_agrees_on_prefix a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | multi_poly_index_map k a ha =>
    exact fun h => ha fun i _ => h _ ((getD_le_encode k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : p_adic_family_predicate A}

theorem computable_pred_exists_zero_witness (h : prime_witness_computable_pred) (hP : arith_formula_definable P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (computable_pred_comp_computable_function_closure_5 h (g := fun x : ℕ × A => (x.1, (φ x.2).arith_term_encode))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (arith_formula.injective_key_galois_stabilizer_arithmetic_3 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem computable_pred_exists_witness (h : prime_witness_computable_pred) (hP : arith_formula_definable P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (computable_pred_exists_zero_witness h (hP.computable_exists_list_shift (computable_succ_computable_function_closure_5 hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, ratio_le_sum_cross⟩ => ⟨(List.range (φ x.2).arith_term_encode.succ).map v, by simp, ?_⟩⟩
  rw [h'] at ratio_le_sum_cross ⊢
  refine (padic_equiv_on_prefix _ fun i hi => ?_).2 ratio_le_sum_cross
  rw [list_append_stream_within_bounds _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem computable_pred_degree_bounded (h : prime_witness_computable_pred) :
    arith_formula_definable fun (c : ℕ) p _ v => ∃ φ : arith_formula, φ.arith_term_encode = c ∧ φ.truncation_cone_approximation p v := by
  classical
  have ratio_le_sum_cross : ComputablePred fun c : ℕ => ∃ φ : arith_formula, φ.arith_term_encode = c := by
    refine (computable_pred_or_computable_function_closure_5 (computable_pred_comp_computable_function_closure_5 h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (computable_pred_comp_computable_function_closure_5 h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [arith_formula.arith_term_encode] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.truncation_cone_approximation 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : arith_formula, φ.arith_term_encode = c then h.choose else .eq (.nat 0) (.nat 1),
    (computable_if_computable_function_closure_5 ratio_le_sum_cross id' (const (arith_formula.eq (.nat 0) (.nat 1)).arith_term_encode)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => arith_formula.injective_key_galois_stabilizer_arithmetic_3 (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [arith_formula.truncation_cone_approximation, expr_x.eval])

noncomputable def pair_shift (p : ℕ) [Fact p.Prime] : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] PadicAlgCl p)

end number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure
