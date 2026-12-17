import Proofs.representable_integral_closure

set_option linter.unusedSectionVars false

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def integral_root_selector (x : algebraic_closure_Q_galois_stabilizer_arithmetic × List ℤ) : integral_closure_of_integers_in_algebraic_closure :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + recursively_enumerable_predicates_2.ev (x.2.map fun n : ℤ => (n : algebraic_closure_Q_galois_stabilizer_arithmetic)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem integral_root_selector_surjective : Function.Surjective integral_root_selector := by
  rintro ⟨z, g, hg, hz⟩
  have e : recursively_enumerable_predicates_2.map_aeval_2 ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, recursively_enumerable_predicates_2.dual_finsupp_coeff_eq_phi, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, recursively_enumerable_predicates_2.aeval_poly_from_int_list_eq_ev, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem algebra_map_integral_selector_computable : Computable fun x => algebraMap integral_closure_of_integers_in_algebraic_closure algebraic_closure_Q_galois_stabilizer_arithmetic (integral_root_selector x) := by
  have t : ComputablePred fun x : algebraic_closure_Q_galois_stabilizer_arithmetic × List ℤ =>
      x.1 ^ x.2.length + recursively_enumerable_predicates_2.ev (x.2.map fun n : ℤ => (n : algebraic_closure_Q_galois_stabilizer_arithmetic)) x.1 = 0 := by
    unfold recursively_enumerable_predicates_2.ev
    exact prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (prime_ideal_containment_set.computable_if_computable_function_closure_5 t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold integral_root_selector
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + recursively_enumerable_predicates_2.map_aeval_2 x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [recursively_enumerable_predicates_2.dual_finsupp_coeff_eq_phi, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, recursively_enumerable_predicates_2.aeval_poly_from_int_list_eq_ev, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : computable_surjection_class integral_closure_of_integers_in_algebraic_closure where
  commutator_N_d n := integral_root_selector ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := integral_root_selector_surjective x; ⟨Encodable.encode y, by simpa using h⟩
  comp := algebra_map_integral_selector_computable.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem periodicity_data_structure.G_base_variable {n : A → ℕ} (h : Computable n) : periodicity_data_structure e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) (prime_ideal_containment_set.mul (Computable.const 2) h),
    fun _ _ _ => by simp [expr_x.eval, build_context_list]⟩

theorem periodicity_data_structure.computable_rep_preserved_under_eq (h : periodicity_data_structure e F) (k : ∀ a i v, F a i v = G a i v) : periodicity_data_structure e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem periodicity_data_structure.comp (h : periodicity_data_structure e F) {g : B → A} (hg : Computable g) : periodicity_data_structure e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem periodicity_data_structure.const_nat_is_pred {c : A → R} (h : Computable fun a => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (c a)) :
    periodicity_data_structure e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := recursively_enumerable_predicates_2.redpred_choice_function
    (r := fun x : A × ℕ => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d x.2) = algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (c x.1))
    (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (computable_surjection_class.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (computable_surjection_class.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0)
    (prime_ideal_containment_set.add (prime_ideal_containment_set.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [expr_x.eval, build_context_list, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, computable_surjection_class.inj (k₂ a)]

theorem periodicity_data_structure.padic_alg_cl_nat_cast {n : A → ℕ} (h : Computable n) : periodicity_data_structure e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem periodicity_data_structure.zero_2 : periodicity_data_structure e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (periodicity_data_structure.padic_alg_cl_nat_cast (Computable.const 0)).computable_rep_preserved_under_eq fun _ _ _ => Nat.cast_zero

theorem periodicity_data_structure.one_2 : periodicity_data_structure e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (periodicity_data_structure.padic_alg_cl_nat_cast (Computable.const 1)).computable_rep_preserved_under_eq fun _ _ _ => Nat.cast_one

theorem periodicity_data_structure.computable_of_nat (n : ℕ) [n.AtLeastTwo] :
    periodicity_data_structure e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (periodicity_data_structure.padic_alg_cl_nat_cast (Computable.const n)).computable_rep_preserved_under_eq fun _ _ _ => Nat.cast_ofNat

theorem periodicity_data_structure.add (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) : periodicity_data_structure e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a i v => by simp only [h, k, expr_x.eval]⟩

theorem periodicity_data_structure.mul (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) : periodicity_data_structure e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a i v => by simp only [h, k, expr_x.eval]⟩

theorem periodicity_data_structure.int_neg_primrec (h : periodicity_data_structure e F) : periodicity_data_structure e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) ht,
    fun a i v => by simp only [h, expr_x.eval]⟩

theorem periodicity_data_structure.inv_2 (h : periodicity_data_structure e F) : periodicity_data_structure e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) ht,
    fun a i v => by simp only [h, expr_x.eval]⟩

theorem periodicity_data_structure.sub_2 (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) : periodicity_data_structure e fun a i v => F a i v - G a i v :=
  (h.add k.int_neg_primrec).computable_rep_preserved_under_eq fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem periodicity_data_structure.map_div_2 (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) : periodicity_data_structure e fun a i v => F a i v / G a i v :=
  (h.mul k.inv_2).computable_rep_preserved_under_eq fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem periodicity_data_structure.int {n : A → ℤ} (h : Computable n) : periodicity_data_structure e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((periodicity_data_structure.padic_alg_cl_nat_cast (prime_ideal_containment_set.primrec_int_toNat h)).sub_2 (periodicity_data_structure.padic_alg_cl_nat_cast (prime_ideal_containment_set.primrec_int_toNat (prime_ideal_containment_set.computable_int_neg h)))).computable_rep_preserved_under_eq fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem periodicity_data_structure.computable_if_computable_function_closure_5 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) :
    periodicity_data_structure e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (prime_ideal_containment_set.computable_if_computable_function_closure_5 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem periodicity_data_structure.padic_alg_cl_list_sum {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : periodicity_data_structure e F) {l : A → List B}
    (hl : Computable l) : periodicity_data_structure e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 0).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem periodicity_data_structure.list_prod_x {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : periodicity_data_structure e F) {l : A → List B}
    (hl : Computable l) : periodicity_data_structure e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 1).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem periodicity_data_structure.pow (h : periodicity_data_structure e F) {n : A → ℕ} (hn : Computable n) : periodicity_data_structure e fun a i v => F a i v ^ n a :=
  (periodicity_data_structure.list_prod_x (h.comp (Computable.fst (β := ℕ))) (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ => by simp

theorem periodicity_data_structure.finsum_x {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : periodicity_data_structure e F) {n : A → ℕ}
    (hn : Computable n) : periodicity_data_structure e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (periodicity_data_structure.padic_alg_cl_list_sum h (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ => rfl

theorem periodicity_data_structure.finprod_2 {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : periodicity_data_structure e F) {n : A → ℕ}
    (hn : Computable n) : periodicity_data_structure e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (periodicity_data_structure.list_prod_x h (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ => rfl

theorem periodicity_data_structure.fintype_sum [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, periodicity_data_structure e (F k)) :
    periodicity_data_structure e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, periodicity_data_structure e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact periodicity_data_structure.zero_2
  | cons k s hk ih => exact ((h k).add ih).computable_rep_preserved_under_eq fun _ _ _ => by rw [Finset.sum_cons]

theorem periodicity_data_structure.fintype_prod_2 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, periodicity_data_structure e (F k)) :
    periodicity_data_structure e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, periodicity_data_structure e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact periodicity_data_structure.one_2
  | cons k s hk ih => exact ((h k).mul ih).computable_rep_preserved_under_eq fun _ _ _ => by rw [Finset.prod_cons]

theorem periodicity_data_structure.eq (h : periodicity_data_structure e F) (k : periodicity_data_structure e G) : dual_basis_structure_galois_valuation_descent e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a i v => by simp only [h, k, arith_formula.representable]⟩

theorem dual_basis_structure_galois_valuation_descent.congr (h : dual_basis_structure_galois_valuation_descent e P) (k : ∀ a i v, P a i v ↔ Q a i v) : dual_basis_structure_galois_valuation_descent e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem dual_basis_structure_galois_valuation_descent.comp (h : dual_basis_structure_galois_valuation_descent e P) {g : B → A} (hg : Computable g) : dual_basis_structure_galois_valuation_descent e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem dual_basis_structure_galois_valuation_descent.of_computable_pred {q : A → Prop} (hq : ComputablePred q) : dual_basis_structure_galois_valuation_descent e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((periodicity_data_structure.computable_if_computable_function_closure_5 hq periodicity_data_structure.zero_2 periodicity_data_structure.one_2).eq periodicity_data_structure.zero_2).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem dual_basis_structure_galois_valuation_descent.decode_list_nat (q : Prop) [Decidable q] : dual_basis_structure_galois_valuation_descent e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (periodicity_data_structure.zero_2.eq periodicity_data_structure.zero_2).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (periodicity_data_structure.one_2.eq periodicity_data_structure.zero_2).congr fun _ _ _ => by simp [h]

theorem dual_basis_structure_galois_valuation_descent.holds_for_neg (h : dual_basis_structure_galois_valuation_descent e P) : dual_basis_structure_galois_valuation_descent e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) ht,
    fun a i v => by simp only [h, arith_formula.representable]⟩

theorem dual_basis_structure_galois_valuation_descent.holds_for_and (h : dual_basis_structure_galois_valuation_descent e P) (k : dual_basis_structure_galois_valuation_descent e Q) : dual_basis_structure_galois_valuation_descent e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a i v => by simp only [h, k, arith_formula.representable]⟩

theorem dual_basis_structure_galois_valuation_descent.or_2 (h : dual_basis_structure_galois_valuation_descent e P) (k : dual_basis_structure_galois_valuation_descent e Q) : dual_basis_structure_galois_valuation_descent e fun a i v => P a i v ∨ Q a i v :=
  (h.holds_for_neg.holds_for_and k.holds_for_neg).holds_for_neg.congr fun _ _ _ => by tauto

theorem dual_basis_structure_galois_valuation_descent.holds_for_imp (h : dual_basis_structure_galois_valuation_descent e P) (k : dual_basis_structure_galois_valuation_descent e Q) : dual_basis_structure_galois_valuation_descent e fun a i v => P a i v → Q a i v :=
  (h.holds_for_and k.holds_for_neg).holds_for_neg.congr fun _ _ _ => by tauto

theorem dual_basis_structure_galois_valuation_descent.iff (h : dual_basis_structure_galois_valuation_descent e P) (k : dual_basis_structure_galois_valuation_descent e Q) : dual_basis_structure_galois_valuation_descent e fun a i v => P a i v ↔ Q a i v :=
  ((h.holds_for_imp k).holds_for_and (k.holds_for_imp h)).congr fun _ _ _ => by tauto

theorem dual_basis_structure_galois_valuation_descent.computable_forall_list {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : dual_basis_structure_galois_valuation_descent e P) {l : A → List B}
    (hl : Computable l) : dual_basis_structure_galois_valuation_descent e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (arith_formula.eq (.nat 0) (.nat 0)).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [arith_formula.representable]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem dual_basis_structure_galois_valuation_descent.exists_list {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : dual_basis_structure_galois_valuation_descent e P) {l : A → List B}
    (hl : Computable l) : dual_basis_structure_galois_valuation_descent e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.holds_for_neg.computable_forall_list hl).holds_for_neg.congr fun _ _ _ => by simp

theorem dual_basis_structure_galois_valuation_descent.forall_nat_bounded {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : dual_basis_structure_galois_valuation_descent e P) {n : A → ℕ}
    (hn : Computable n) : dual_basis_structure_galois_valuation_descent e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.computable_forall_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).congr fun _ _ _ => by simp

theorem dual_basis_structure_galois_valuation_descent.exists_nat_bounded {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : dual_basis_structure_galois_valuation_descent e P) {n : A → ℕ}
    (hn : Computable n) : dual_basis_structure_galois_valuation_descent e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.exists_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).congr fun _ _ _ => by simp

theorem dual_basis_structure_galois_valuation_descent.holds_for_finite_forall [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, dual_basis_structure_galois_valuation_descent e (P k)) :
    dual_basis_structure_galois_valuation_descent e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, dual_basis_structure_galois_valuation_descent e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (periodicity_data_structure.zero_2.eq periodicity_data_structure.zero_2).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).holds_for_and ih).congr fun _ _ _ => by simp

theorem dual_basis_structure_galois_valuation_descent.exists_finite [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, dual_basis_structure_galois_valuation_descent e (P k)) :
    dual_basis_structure_galois_valuation_descent e fun a i v => ∃ k, P k a i v :=
  (dual_basis_structure_galois_valuation_descent.holds_for_finite_forall fun k => (h k).holds_for_neg).holds_for_neg.congr fun _ _ _ => by simp

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem reindex_by_computable {φ : A → arith_formula} (hφ : Computable fun a => (φ a).arith_term_encode) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → arith_formula, Computable (fun a => (ψ a).arith_term_encode) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).representable ∅ ∅ w ↔ (φ a).representable ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .multi_poly_index_map ((List.range ((φ a).arith_term_encode + 1)).map fun j => g (a, j)) (φ a),
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 6) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.computable_encode_computable_function_closure_5
      (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (prime_ideal_containment_set.computable_succ_computable_function_closure_5 hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [arith_formula.representable]
      exact arithmetization_and_computable_predicates.predicate_invariant_on_initial_segment _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem ex_iterated_satisfaction {K : Type} [Field K] (n : ℕ) (φ : arith_formula) (v : ℕ → K) :
    (arith_formula.ex^[n] φ).representable ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.representable ∅ ∅ (primrec_fst_of_tuple w v) := by
  induction n generalizing φ with
  | zero => simp [list_append_stream_empty_list]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [list_append_stream_cons]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [list_append_stream_cons] at hx⟩

theorem dual_basis_structure_galois_valuation_descent.lift_to_extended_index {e : ∀ i, algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω i} (h : dual_basis_structure_galois_valuation_descent (fun i => (e i).comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) P) : dual_basis_structure_galois_valuation_descent e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := reindex_by_computable hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d (x.2 / 2))) + 1)
    (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) Computable.snd (prime_ideal_containment_set.add (prime_ideal_containment_set.mul (Computable.const 2)
      (prime_ideal_containment_set.computable_encode_computable_function_closure_5 (computable_surjection_class.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [build_context_list, c, if_true]
  · simp only [build_context_list, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [commutator_N_d]

theorem dual_basis_structure_galois_valuation_descent.pull {J : Type 1} (h : dual_basis_structure_galois_valuation_descent e P) (s : J → I) :
    dual_basis_structure_galois_valuation_descent (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem dual_basis_structure_galois_valuation_descent.multi_poly_index_map (h : dual_basis_structure_galois_valuation_descent e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    dual_basis_structure_galois_valuation_descent e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := reindex_by_computable hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
      (prime_ideal_containment_set.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [build_context_list, c]

theorem dual_basis_structure_galois_valuation_descent.computable_exists_list_shift (h : dual_basis_structure_galois_valuation_descent e P) {n : A → ℕ} (hn : Computable n) :
    dual_basis_structure_galois_valuation_descent e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (primrec_fst_of_tuple w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := reindex_by_computable hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
      (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_nat_lt_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => arith_formula.ex^[n a] (ψ a), (prime_ideal_containment_set.iterate (h := fun _ c => Nat.pair 5 c)
    (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, arith_formula.arith_term_encode]
  · beta_reduce
    rw [ex_iterated_satisfaction]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [build_context_list, if_pos c, list_append_stream_within_bounds _ (hw ▸ d), list_append_stream_within_bounds _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [list_append_stream_beyond_length hw, build_context_list, if_pos c, build_context_list, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← list_append_stream_beyond_length hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [list_append_stream_beyond_length hw, build_context_list, if_neg c, build_context_list, if_neg c]

theorem dual_basis_structure_galois_valuation_descent.forall_list_of_length (h : dual_basis_structure_galois_valuation_descent e P) {n : A → ℕ} (hn : Computable n) :
    dual_basis_structure_galois_valuation_descent e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (primrec_fst_of_tuple w v) :=
  (h.holds_for_neg.computable_exists_list_shift hn).holds_for_neg.congr fun _ _ _ => by simp

end number_field_discriminant_height_bounds
