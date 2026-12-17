import Proofs.computable_projection_laws

set_option linter.unusedSectionVars false

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring]

variable (σ) in
noncomputable def list_to_finsupp_count (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem finsupp_count_apply (l : List ℕ) (k : σ) : list_to_finsupp_count σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [prime_ideal_containment_set.computable_ring] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R] [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem equiv_fin_to_variable (k : σ) : family_restrict_to_inr R σ (Fintype.equivFin σ k) = X k := by simp [family_restrict_to_inr]

omit [prime_ideal_containment_set.computable_ring] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R] [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem list_map_prod_monomial (l : List ℕ) : (l.map (family_restrict_to_inr R σ)).prod = monomial (list_to_finsupp_count σ l) 1 := by
  induction l with
  | nil => rw [show list_to_finsupp_count σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [equiv_fin_to_variable, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [finsupp_count_apply, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [family_restrict_to_inr, dif_neg h, one_mul]
      congr 2
      ext j
      rw [finsupp_count_apply, finsupp_count_apply, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [prime_ideal_containment_set.computable_ring] in
theorem multivariate_poly_sum_monomial (m : domain_conditions) :
    map_aeval_2 R σ m = (m.map fun t => monomial (list_to_finsupp_count σ t.1) (commutator_N_d t.2 : R)).sum := by
  simp only [map_aeval_2, list_map_prod_monomial, C_mul_monomial, mul_one]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem computable_list_count {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (prime_ideal_containment_set.computable_list_length_computable_function_closure_5 (prime_ideal_containment_set.computable_list_filter hl (h := fun _ b => decide (b = n))
    (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem computable_finite_sum_number_field_discriminant_height_bounds {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (prime_ideal_containment_set.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] bounded_degree_condition_witness_weighted_valuation indexed_computable_predicate_family

section
variable {R' : Type} [CommRing R'] [Algebra R' algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R'] {f : ∀ i, R' →+* Ω i}

theorem eval2_computable_polynomial (hf : bounded_degree_condition_witness_weighted_valuation e fun (n : ℕ) i (_ : ι → Ω i) => f i (commutator_N_d n)) {m : A → domain_conditions}
    (hm : Computable m) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i x => eval₂ (f i) (fun k => t k a i x) (map_aeval_2 R' σ (m a)) :=
  (bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_list_sum (F := fun y : A × List ℕ × ℕ => fun i x => f i (commutator_N_d y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (prime_ideal_containment_set.snd .snd)).mul (.fintype_prod_2 fun k => ((ht k).comp .fst).pow
      (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) _))) hm).computable_rep_preserved_under_eq fun a i x => by
    rw [multivariate_poly_sum_monomial, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, finsupp_count_apply]

theorem eval2_vanishing_computable (hf : bounded_degree_condition_witness_weighted_valuation e fun (n : ℕ) i (_ : ι → Ω i) => f i (commutator_N_d n))
    {S : A → Finset (MvPolynomial σ R')} (h : support_in_range S) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    indexed_computable_predicate_family e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := eval2_computable_polynomial (t := fun k (y : A × domain_conditions) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × domain_conditions => y.1) .fst
  have h1 := (h0.eq bounded_degree_condition_witness_weighted_valuation.zero_2).computable_forall_list hL
  exact h1.congr fun a i x => by simp [k, eval_monomial_list_to_finset]

theorem computable_vanishing_of_finite_set_number_field_discriminant_height_bounds_2 {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : bounded_degree_condition_witness_weighted_valuation e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (commutator_N_d n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : support_in_range S) (ht : ∀ j k, bounded_degree_condition_witness_weighted_valuation e fun a i x => t a i x j k) :
    indexed_computable_predicate_family e fun a i x => katznelson_vanishing_condition (f i) (S a) (t a i x) := by
  have h0 := eval2_vanishing_computable hf h fun y : Σ j, d j =>
    (bounded_degree_condition_witness_weighted_valuation.G_base_variable (Sum.inr y.1)).mul ((ht y.1 y.2).sum_option_equiv Sum.inl)
  exact indexed_computable_predicate_family.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem computable_sequence_evaluation : bounded_degree_condition_witness_weighted_valuation e fun (n : ℕ) i (_ : ι → Ω i) => e i (commutator_N_d n) := .const_nat_is_pred computable_surjection_class.comp

theorem computable_composed_ring_hom_evaluation {e : ∀ i, algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω i} :
    bounded_degree_condition_witness_weighted_valuation e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) (commutator_N_d n) :=
  bounded_degree_condition_witness_weighted_valuation.const_nat_is_pred (c := fun n => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d n)) computable_surjection_class.comp

theorem computable_list_indexed_evaluation_number_field_discriminant_height_bounds {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    bounded_degree_condition_witness_weighted_valuation e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact bounded_degree_condition_witness_weighted_valuation.zero_2.computable_rep_preserved_under_eq fun _ _ _ => by simp
  | cons k l ih =>
    refine (bounded_degree_condition_witness_weighted_valuation.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 hn (.const 0)) (ht k) (ih (prime_ideal_containment_set.sub_2 hn (.const 1)))).computable_rep_preserved_under_eq fun a i x => ?_
    cases n a <;> simp

theorem surjective_polynomial_encoding : Function.Surjective (map_aeval_2 R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := computable_surjection_class.surj a
    exact ⟨[([], n)], by simp [map_aeval_2]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [map_aeval_2]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [map_aeval_2, map_aeval_2, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, equiv_fin_to_variable]
    ring

theorem surjective_alternative_polynomial_encoding : Function.Surjective (eval_monomial_list_to_finset R σ) := fun S => by
  obtain ⟨L, hL⟩ := (surjective_polynomial_encoding (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [eval_monomial_list_to_finset, hL]⟩

theorem total_degree_bound_of_encoding (m : domain_conditions) : (map_aeval_2 R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (family_restrict_to_inr R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold family_restrict_to_inr
      split_ifs <;> simp
  induction m with
  | nil => simp [map_aeval_2]
  | cons s m ih =>
    rw [map_aeval_2, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem support_in_range.identity_is_polynomial_growth : support_in_range (eval_monomial_list_to_finset R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem support_in_range.const (S : Finset (MvPolynomial σ R)) : support_in_range fun _ : A => S :=
  let ⟨L, h⟩ := surjective_alternative_polynomial_encoding S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem support_in_range.comp (h : support_in_range S) {g : B → A} (hg : Computable g) : support_in_range fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem bounded_degree_condition_witness_weighted_valuation.map_aeval_2 {m : A → domain_conditions} (hm : Computable m) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i x => eval₂ (e i) (fun k => t k a i x) (number_field_discriminant_height_bounds.map_aeval_2 R σ (m a)) :=
  eval2_computable_polynomial computable_sequence_evaluation hm ht

theorem bounded_degree_condition_witness_weighted_valuation.sparse_poly_formal_derivative {m : A → domain_conditions} (hm : Computable m) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) (j : σ) :
    bounded_degree_condition_witness_weighted_valuation e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (number_field_discriminant_height_bounds.map_aeval_2 R σ (m a))) := by
  classical
  refine (bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_list_sum (F := fun y : A × List ℕ × ℕ => fun i x => e i (commutator_N_d y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((computable_sequence_evaluation.comp (prime_ideal_containment_set.snd .snd)).mul (.padic_alg_cl_nat_cast (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) _))).mul
      (.fintype_prod_2 fun k => ((ht k).comp .fst).pow
      (prime_ideal_containment_set.sub_2 (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) _) (.const _)))) hm).computable_rep_preserved_under_eq fun a i x => ?_
  rw [multivariate_poly_sum_monomial, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, finsupp_count_apply]

theorem bounded_degree_condition_witness_weighted_valuation.height_aeval_T {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) : bounded_degree_condition_witness_weighted_valuation e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (bounded_degree_condition_witness_weighted_valuation.const_nat_is_pred (c := fun _ => c) (.const _)).computable_rep_preserved_under_eq fun _ _ _ => by simp
  | add p q h k => exact (h.add k).computable_rep_preserved_under_eq fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).computable_rep_preserved_under_eq fun _ _ _ => by simp

theorem bounded_degree_condition_witness_weighted_valuation.computable_composed_eval_of_encoded_polynomial {e : ∀ i, algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω i} {m : A → domain_conditions} (hm : Computable m) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i x => eval₂ ((e i).comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) (fun k => t k a i x) (number_field_discriminant_height_bounds.map_aeval_2 R σ (m a)) :=
  eval2_computable_polynomial computable_composed_ring_hom_evaluation hm ht

theorem indexed_computable_predicate_family.root_set (h : support_in_range S) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    indexed_computable_predicate_family e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  eval2_vanishing_computable computable_sequence_evaluation h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem indexed_computable_predicate_family.substitution_preserves_property (h : support_in_range S) (ht : ∀ j k, bounded_degree_condition_witness_weighted_valuation e fun a i x => t a i x j k) :
    indexed_computable_predicate_family e fun a i x => katznelson_vanishing_condition (e i) (S a) (t a i x) :=
  computable_vanishing_of_finite_set_number_field_discriminant_height_bounds_2 computable_sequence_evaluation h ht

theorem indexed_computable_predicate_family.alg_hom_composition_identity {e : ∀ i, algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω i} (h : support_in_range S) (ht : ∀ j k, bounded_degree_condition_witness_weighted_valuation e fun a i x => t a i x j k) :
    indexed_computable_predicate_family e fun a i x => katznelson_vanishing_condition ((e i).comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) (S a) (t a i x) :=
  computable_vanishing_of_finite_set_number_field_discriminant_height_bounds_2 computable_composed_ring_hom_evaluation h ht

end

theorem weighted_homogeneous_computable {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : domain_conditions × List ℕ =>
    IsWeightedHomogeneous w (map_aeval_2 R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (domain_conditions × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d s.2) else 0).sum :=
    prime_ideal_containment_set.computable_list_sum_computable_function_closure_2 (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst) (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_finite_forall_computable_function_closure_5 fun k => prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) _)
      (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 (prime_ideal_containment_set.snd .fst)) _)) (computable_surjection_class.comp.comp (prime_ideal_containment_set.snd .snd)) (.const 0)))
  refine (prime_ideal_containment_set.computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : domain_conditions × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (prime_ideal_containment_set.computable_pred_imp_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 h1 (.const 0)).not (prime_ideal_containment_set.computable_pred_finite_forall_computable_function_closure_5 fun j => prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5
    (computable_finite_sum_number_field_discriminant_height_bounds fun k => prime_ideal_containment_set.mul (computable_list_count (prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (prime_ideal_containment_set.computable_list_getD_computable_function_closure_5 (prime_ideal_containment_set.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (map_aeval_2 R σ m).coeff d =
      (m.map fun s => if list_to_finsupp_count σ s.1 = d then (commutator_N_d s.2 : R) else 0).sum := fun d => by
    rw [multivariate_poly_sum_monomial, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d s.2) else 0).sum = 0 ↔ (map_aeval_2 R σ m).coeff (list_to_finsupp_count σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (computable_surjection_class.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, finsupp_count_apply]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (list_to_finsupp_count σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, finsupp_count_apply]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, list_to_finsupp_count σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end number_field_discriminant_height_bounds
