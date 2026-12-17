import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace bounded_complexity_encoding
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

theorem interleave_even_index_polynomial_index_transformations (x z : ℕ → ℂ) (k : ℕ) : matrix_patch x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold matrix_patch; simp only [h, ite_true]; congr 1; omega

theorem interleave_odd_index_equals_y (x z : ℕ → ℂ) (k : ℕ) : matrix_patch x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold matrix_patch; simp only [h, ite_false]; congr 1; omega

theorem interleave_deinterleave_inv (w : ℕ → ℂ) (j : ℕ) : matrix_patch (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold matrix_patch; simp only [h, ite_true]; congr 1; omega
  · unfold matrix_patch; simp only [h, ite_false]; congr 1; omega

theorem primcodable_predicate_equivalence_preserves {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : arithmetically_definable_computable_polynomial_axioms_and_schanuel R)
    (e : ∀ a x, S a x ↔ R a x) : arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem is_primcodable : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (E : List signed_nat_list) x => satisfiable_by_interleave E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem negation_preservation (C : computable_negation_closure) :
    ∃ N : List signed_nat_list → List signed_nat_list, Computable N ∧ ∀ E x, ¬satisfiable_by_interleave E x ↔ satisfiable_by_interleave (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List signed_nat_list) (fun E x => satisfiable_by_interleave E x) is_primcodable
  exact ⟨N, hN, h⟩

theorem zero_set_computable (T : hypotheses) : ∃ Z : signed_nat_list → List signed_nat_list, Computable Z ∧
    ∀ c x, aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ satisfiable_by_interleave (Z c) x := by
  obtain ⟨Z, morphism_evaluation_at_points, h⟩ := (T.arith_def_axioms.zero (p := fun c : signed_nat_list => signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, morphism_evaluation_at_points, h⟩

def list_of_lists_satisfies (L : List (List signed_nat_list)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, satisfiable_by_interleave (L.getD k []) fun i => x (Nat.pair k i)

theorem list_of_lists_to_single (T : hypotheses) :
    ∃ A : List (List signed_nat_list) → List signed_nat_list, Computable A ∧ ∀ L x, list_of_lists_satisfies L x ↔ satisfiable_by_interleave (A L) x := by
  have h1 := T.arith_def_axioms.comp (α := List (List signed_nat_list) × ℕ) (β := List signed_nat_list) (R := fun E x => satisfiable_by_interleave E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) is_primcodable
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.arith_def_axioms.all (l := fun L : List (List signed_nat_list) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev interleave_code_type : Type := List signed_nat_list × List (Option (Bool × ℕ))

def interleave_index_decode (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def interleave_value_select (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def interleave_satisfaction (a : interleave_code_type) (x : ℕ → ℂ) : Prop := ∃ z, satisfiable_by_interleave a.1 fun i => interleave_value_select a.2 x z i

theorem interleave_decode_primrec : Primrec fun q : interleave_code_type × ℕ => interleave_index_decode q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : interleave_code_type × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold interleave_index_decode
  cases q.1.2.getD q.2 none <;> rfl

theorem interleave_index_value_commute (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    matrix_patch x z (interleave_index_decode s i) = interleave_value_select s x (fun k => z (k + 1)) i := by
  unfold interleave_index_decode interleave_value_select
  cases s.getD i none with
  | none => simpa using (interleave_odd_index_equals_y x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact interleave_even_index_polynomial_index_transformations x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact interleave_odd_index_equals_y x z (k + 1)

theorem computable_iff_exists_initial_zero_sequence (a : interleave_code_type) (x : ℕ → ℂ) :
    interleave_satisfaction a x ↔ ∃ z, (satisfiable_by_interleave a.1 fun i => matrix_patch x z (interleave_index_decode a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨cons_nat 0 z, (congrArg (satisfiable_by_interleave a.1) (funext (interleave_index_value_commute a.2 x (cons_nat 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (satisfiable_by_interleave a.1) (funext (interleave_index_value_commute a.2 x z h0))).mp hz⟩

theorem exists_computable_universal_decoder (T : hypotheses) : ∃ U : interleave_code_type → List signed_nat_list, Computable U ∧ ∀ a x, interleave_satisfaction a x ↔ satisfiable_by_interleave (U a) x := by
  have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : interleave_code_type) (w : ℕ → ℂ) => satisfiable_by_interleave a.1 fun i => w (interleave_index_decode a.2 i) :=
    T.arith_def_axioms.comp (R := fun E x => satisfiable_by_interleave E x) (f := fun a : interleave_code_type => a.1)
      (v := fun q : interleave_code_type × ℕ => interleave_index_decode q.1.2 q.2) is_primcodable Computable.fst interleave_decode_primrec.to_comp
  have h2 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : interleave_code_type) (w : ℕ → ℂ) => w 1 = 0 :=
    primcodable_predicate_equivalence_preserves (T.arith_def_axioms.zero (p := fun _ : interleave_code_type => (X 1 : MvPolynomial ℕ ℤ))
      (T.poly_axioms.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.arith_def_axioms.ex (R := fun (a : interleave_code_type) (x z : ℕ → ℂ) => (satisfiable_by_interleave a.1 fun i => matrix_patch x z (interleave_index_decode a.2 i)) ∧ z 0 = 0)
    (primcodable_predicate_equivalence_preserves (T.arith_def_axioms.and h1 h2) fun a w => by simp [interleave_deinterleave_inv])
  obtain ⟨U, hU, h⟩ := primcodable_predicate_equivalence_preserves h3 (S := interleave_satisfaction) fun a x => computable_iff_exists_initial_zero_sequence a x
  exact ⟨U, hU, h⟩

theorem iff_le_lipschitz_evaluation_approximation_bounds (S : encoding_axioms) {E : List signed_nat_list} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    satisfiable_by_interleave E x ↔ satisfiable_by_interleave E x' :=
  ⟨S.of_target E x x' h, S.of_target E x' x fun i hi => (h i hi).symm⟩

theorem list_of_fn_getD_eq_apply {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem encode_pair_bound_bounded_complexity_encoding {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem encode_bool_bound (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem encode_option_bool_nat_bound (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := encode_pair_bound_bounded_complexity_encoding t.1 t.2
    have h2 := encode_bool_bound t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem mv_poly_coeff_sum_over_superset {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem total_degree_subadditive {V : Type} (p q : MvPolynomial V ℤ) : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (p + q) ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding q := by
  classical
  rw [mv_poly_coeff_sum_over_superset _ support_add, mv_poly_coeff_sum_over_superset p Finset.subset_union_left, mv_poly_coeff_sum_over_superset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem mv_poly_monomial_coeff_sum_le {V : Type} (d : V →₀ ℕ) (k : ℤ) : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (monomial d k) ≤ k.natAbs := by
  classical
  rw [mv_poly_coeff_sum_over_superset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem mv_poly_rename_coeff_sum_le {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (rename φ p) ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (by simp [mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding]) total_degree_subadditive _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact mv_poly_monomial_coeff_sum_le _ _

theorem support_card_le_pow_height {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem mv_poly_support_card_le_coeff_sum {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p := by
  rw [Finset.card_eq_sum_ones, mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem mv_poly_vars_card_le_coeff_sum_times_degree {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (support_card_le_pow_height d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p * p.totalDegree := Nat.mul_le_mul_right _ (mv_poly_support_card_le_coeff_sum p)

end bounded_complexity_encoding
end bounded_height_framework.algebraic_independence_bounding
