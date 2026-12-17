import Proofs.computable_projection_laws
import Proofs.formula_iteration_eval

set_option linter.unusedSectionVars false

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem phi_satisfaction_preservation (φ : arith_formula) : is_constructible_predicate (fun _ _ e v => φ.representable ∅ ∅ (build_context_list e v) : number_field_discriminant_height_bounds.K.root_coefficient_relations R ℕ) :=
  ((formula_empty_set_satisfaction φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (commutator_N_d (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [build_context_list]
      split_ifs <;> simp)

abbrev quintuple_type : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def arithmetic_constraint {S : Type} [CommRing S] (t : quintuple_type) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def encode_constraint_as_formula (t : quintuple_type) : arith_formula := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def conjunction_negation_fold (L : List quintuple_type) (φ : arith_formula) : arith_formula := L.foldr (fun t s => .not (.and (encode_constraint_as_formula t) s.not)) φ

theorem fold_formula_satisfaction_iff {K : Type} [Field K] (L : List quintuple_type) (φ : arith_formula) (v : ℕ → K) : (conjunction_negation_fold L φ).representable ∅ ∅ v ↔
    ((∀ t ∈ L, arithmetic_constraint t fun i => v (2 * i + 1)) → φ.representable ∅ ∅ v) := by
  induction L with
  | nil => simp [conjunction_negation_fold]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem ring_hom_extension_from_constraints {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, arithmetic_constraint t (commutator_N_d (R := R)) → arithmetic_constraint t w) :
    ∃ e : R →+* K, ∀ i, e (commutator_N_d i) = w i := by
  choose g hg using computable_surjection_class.surj (R := R)
  have z : w (g 0) = 0 := by simpa [arithmetic_constraint] using h (g 0, g 0, g 0, g 0, 0) (by simp [arithmetic_constraint, hg])
  have o : w (g 1) = 1 := by simpa [arithmetic_constraint, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [arithmetic_constraint, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [arithmetic_constraint, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [arithmetic_constraint, hg])
           map_add' a b := by
             simpa [arithmetic_constraint, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [arithmetic_constraint, hg]) },
    fun i => by simpa [arithmetic_constraint, z] using h (g 0, g 0, g (commutator_N_d i), i, 0) (by simp [arithmetic_constraint, hg])⟩

theorem unsat_formula_has_constraint_list {φ : arith_formula} (h : ∀ (c : main_construction_polynomial_degree_height_tower R) v, φ.representable ∅ ∅ (build_context_list c.e v)) : ∃ L : List quintuple_type,
    (∀ t ∈ L, arithmetic_constraint t (commutator_N_d (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (conjunction_negation_fold L φ).representable ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (formula_empty_set_satisfaction φ).holds_for_neg
  let p (t : quintuple_type) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      arithmetic_constraint t fun i => v (2 * i + 1) := by simp [p, arithmetic_constraint, sub_eq_zero]
  obtain ⟨S, hS⟩ := constructible_compact_cover h1 (α := {t // arithmetic_constraint t (commutator_N_d (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := prime_spectrum_kernel_realization q
      by_contra n
      obtain ⟨f, hf⟩ := ring_hom_extension_from_constraints (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [build_context_list, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (fold_formula_satisfaction_iff _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem dual_basis_structure_galois_valuation_descent.valid {P : A → ∀ c : main_construction_polynomial_degree_height_tower R, (ℕ → c.Ω) → Prop} (h : dual_basis_structure_galois_valuation_descent main_construction_polynomial_degree_height_tower.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := computable_surjection_class.comp (R := R)
  have h1 : ComputablePred fun t : quintuple_type => arithmetic_constraint t fun i => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d i) :=
    prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (prime_ideal_containment_set.computable_add_computable_function_closure_2_3 (prime_ideal_containment_set.computable_mul_computable_function_closure_2_3 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (prime_ideal_containment_set.computable_add_computable_function_closure_2_3 (d.comp (by fun_prop)) (prime_ideal_containment_set.computable_nat_cast_computable_function_closure_5 (by fun_prop)))
  have v {g : quintuple_type → ℕ} (hg : Computable g) : Computable fun t => (expr_x.var (2 * g t + 1)).arith_term_encode :=
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 0) (prime_ideal_containment_set.add (prime_ideal_containment_set.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : quintuple_type => (encode_constraint_as_formula t).arith_term_encode :=
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 3)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (v .fst) (v (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd)))) (v (prime_ideal_containment_set.computable_fst_computable_function_closure_5 (prime_ideal_containment_set.snd .snd)))))
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (v (prime_ideal_containment_set.computable_fst_computable_function_closure_5 (prime_ideal_containment_set.snd (prime_ideal_containment_set.snd .snd))))
        (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 1) (prime_ideal_containment_set.snd (prime_ideal_containment_set.snd (prime_ideal_containment_set.snd .snd)))))))
  have h3 : Computable fun x : A × List quintuple_type => (conjunction_negation_fold x.2 (φ x.1)).arith_term_encode :=
    (prime_ideal_containment_set.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (encode_constraint_as_formula t).arith_term_encode (Nat.pair 3 s)))) (s := fun x => (φ x.1).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (h2.comp (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))
        (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (.const 3) (prime_ideal_containment_set.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [conjunction_negation_fold]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : quintuple_type) : (arithmetic_constraint t fun i => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d i)) ↔ arithmetic_constraint t (commutator_N_d (R := R)) := by
    rw [arithmetic_constraint, arithmetic_constraint, ← (computable_surjection_class.inj (R := R)).eq_iff]
    simp
  refine (recursively_enumerable_predicates_2.redpred_exists_snd (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 (prime_ideal_containment_set.computable_pred_forall_mem_list_computable_function_closure_5 (r := fun _ t => arithmetic_constraint t fun i => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d i))
    (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 h1 Computable.snd) Computable.snd).to_re
    (computable_formula_repred h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, nat_index_eq, pair_two_eq_add⟩ c v
    refine (h a c v).2 ((fold_formula_satisfaction_iff _ _ _).1 (pair_two_eq_add c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : build_context_list c.e v (2 * i + 1) = c.e (commutator_N_d i) := by
      rw [build_context_list, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [arithmetic_constraint, o] using congrArg c.e ((e t).1 (nat_index_eq t ht))
  · obtain ⟨L, nat_index_eq, pair_two_eq_add⟩ := unsat_formula_has_constraint_list fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (nat_index_eq t ht), pair_two_eq_add⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem finite_type_injection_into_option_list (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem indexed_computable_predicate_family.valid [Finite ι] {P : A → ∀ c : main_construction_polynomial_degree_height_tower R, (ι → c.Ω) → Prop} (h : indexed_computable_predicate_family main_construction_polynomial_degree_height_tower.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := finite_type_injection_into_option_list ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem indexed_computable_predicate_family.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : indexed_computable_predicate_family e P) :
    ∃ Q : A → number_field_discriminant_height_bounds.K.root_coefficient_relations R ι, indexed_computable_predicate_family main_construction_polynomial_degree_height_tower.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, is_constructible_predicate (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := finite_type_injection_into_option_list ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).representable ∅ ∅ (build_context_list e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : dual_basis_structure_galois_valuation_descent main_construction_polynomial_degree_height_tower.e fun a (c : main_construction_polynomial_degree_height_tower R) v => (φ a).representable ∅ ∅ (build_context_list c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : indexed_computable_predicate_family main_construction_polynomial_degree_height_tower.e fun a (c : main_construction_polynomial_degree_height_tower R) (x : Option ι → c.Ω) =>
        (φ a).representable ∅ ∅ (build_context_list c.e fun i => x (l.getD i none)) := fun m =>
      (b.multi_poly_index_map (g := fun y => (l.map m).getD y.2 (m none))
        (prime_ideal_containment_set.computable_list_getD_computable_function_closure_5 (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [bounded_degree_condition_witness_weighted_valuation.zero_2, bounded_degree_condition_witness_weighted_valuation.G_base_variable _]
  · refine ((phi_satisfaction_preservation (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem indexed_computable_predicate_family.def [Finite ι] {P : A → number_field_discriminant_height_bounds.K.root_coefficient_relations R ι} (h : indexed_computable_predicate_family main_construction_polynomial_degree_height_tower.e fun a c x => P a c.Ω c.e x) (a : A) :
    is_constructible_predicate (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* K}

theorem indexed_computable_predicate_family.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : main_construction_polynomial_degree_height_tower algebraic_closure_Q_galois_stabilizer_arithmetic) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (is_constructible_predicate.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (is_constructible_predicate.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).sum_option_equiv Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (indexed_computable_predicate_family.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.sum_option_equiv Sum.inr)).holds_for_neg.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem indexed_computable_predicate_family.computable_pred_from {P : A → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (indexed_computable_predicate_family.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem indexed_computable_predicate_family.alg_indep_elim [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => K') (tale_point_data (f.comp ε)) fun a _ x => P a x) :
    indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem indexed_computable_predicate_family.lift_to_QD {P : ∀ (L : Type) [Field L], (integral_closure_of_integers_in_algebraic_closure →+* L) → Prop}
    (h : indexed_computable_predicate_family main_construction_polynomial_degree_height_tower.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap integral_closure_of_integers_in_algebraic_closure algebraic_closure_Q_galois_stabilizer_arithmetic))) : representable_via id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : integral_closure_of_integers_in_algebraic_closure →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine representable_via.replace_form ((recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 Computable.id (.const 0)).not.to_re
    (((bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_nat_cast Computable.id).eq bounded_degree_condition_witness_weighted_valuation.zero_2).holds_for_neg.holds_for_imp (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ integral_closure_of_integers_in_algebraic_closure _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact is_constructible_predicate.lift_to_QD (indexed_computable_predicate_family.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem eval_zero_var_zsatisfies.holds_operator_norm_indicator_properties [Finite ι] {Z : (ι → K) → Prop} (h : eval_zero_var_zsatisfies ε Z) : representable_via id fun X : List algebraic_closure_Q_galois_stabilizer_arithmetic =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := finite_type_injection_into_option_list ι
  obtain ⟨φ, -, h⟩ := h n
  refine representable_via.val ((List.range ((φ ()).arith_term_encode + 1)).map commutator_N_d) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((arithmetization_and_computable_predicates.predicate_invariant_on_initial_segment _ fun i hi => ?_).1
    (((formula_empty_set_satisfaction (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [build_context_list]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end number_field_discriminant_height_bounds
