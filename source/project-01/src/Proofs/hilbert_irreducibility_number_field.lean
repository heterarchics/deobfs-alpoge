import Proofs.arithmetic_constraint_encoding
import Proofs.monomial_computability
import Proofs.galois_stable_product_condition

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

theorem gen_from_step_converse (M : field_structure_def) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* K}

theorem eval_zero_var_zsatisfies.homogeneous_ideal_generation {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : eval_zero_var_zsatisfies ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (katznelson_vanishing_condition (ε.comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) S P ↔ Z P)) :
    representable_via (eval_monomial_list_to_finset R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (katznelson_vanishing_condition (ε.comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) S P ↔ Z P) := by
  refine .replace_form (ComputablePred.to_re ((indexed_computable_predicate_family.decide (ε := ε)
    (P := fun (L : List domain_conditions) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (katznelson_vanishing_condition (ε.comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) (eval_monomial_list_to_finset R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.holds_for_imp (.holds_for_finite_forall fun j => (indexed_computable_predicate_family.reindex_preserves_property_constructible_predicate_algebraic_geometry fun k => (⟨j, k⟩ : Σ j, d j)).holds_for_neg)
      (.iff (.alg_hom_composition_identity .identity_is_polynomial_growth fun j k => .G_base_variable _) (indexed_computable_predicate_family.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := surjective_alternative_polynomial_encoding S
  exact ⟨L, k⟩

theorem eval_zero_var_zsatisfies.step_indicator_diff_orthogonal_pair_lattice_steps [Fintype κ] {P : (κ → K) → K → Prop}
    (h : eval_zero_var_zsatisfies ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : representable_via (eval_monomial_list_to_finset algebraic_closure_Q_galois_stabilizer_arithmetic (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .replace_form ((indexed_computable_predicate_family.decide (ε := ε) (P := fun (L : List domain_conditions) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (map_aeval_2 algebraic_closure_Q_galois_stabilizer_arithmetic _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (map_aeval_2 algebraic_closure_Q_galois_stabilizer_arithmetic _ m) ≠ 0)
    (.holds_for_imp (indexed_computable_predicate_family.comp h (.const ())) (indexed_computable_predicate_family.exists_list (P := fun (a : List domain_conditions × domain_conditions) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (map_aeval_2 algebraic_closure_Q_galois_stabilizer_arithmetic _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (map_aeval_2 algebraic_closure_Q_galois_stabilizer_arithmetic _ a.2) ≠ 0)
      (.holds_for_and (bounded_degree_condition_witness_weighted_valuation.eq (.map_aeval_2 .snd fun o => by cases o <;> exact .G_base_variable _) .zero_2)
        (.ae_exists_of_option (bounded_degree_condition_witness_weighted_valuation.eq (.map_aeval_2 .snd fun o => by cases o <;> exact .G_base_variable _) .zero_2).holds_for_neg)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [eval_monomial_list_to_finset, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, modular_e4⟩ := indexed_computable_predicate_family.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((modular_e4 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (mem_constructible_set_iff _ T)
  obtain ⟨L, hL⟩ := surjective_alternative_polynomial_encoding (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    option_eval_decomposition_constructible_predicate_algebraic_geometry ε x z c.f
  have g_at_base : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot g_at_base)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem fiber_cardinality_bound_number_field_discriminant_height_bounds [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (indexed_computable_predicate_family.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.sum_option_equiv fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem fiber_complement_cardinality_dichotomy {Q : number_field_discriminant_height_bounds.K.root_coefficient_relations algebraic_closure_Q_galois_stabilizer_arithmetic (Option ι)} (h : is_constructible_predicate Q) (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic ι s).natDegree, fun x => ?_⟩
    have e := fun y => option_eval_decomposition_constructible_predicate_algebraic_geometry ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft algebraic_closure_Q_galois_stabilizer_arithmetic ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem indexed_computable_predicate_family.finite_2 [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    indexed_computable_predicate_family (Ω := fun _ => K) (tale_point_data ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, real_combined_power_bound⟩ := prime_ideal_containment_set.computable_choice (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (indexed_computable_predicate_family.decide (ε := ε) (.or_2 (fiber_cardinality_bound_number_field_discriminant_height_bounds (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (fiber_cardinality_bound_number_field_discriminant_height_bounds (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).holds_for_neg .snd))) fun a => by
    obtain ⟨Q, -, hQ, modular_e4⟩ := indexed_computable_predicate_family.lift h
    obtain ⟨n, hn⟩ := fiber_complement_cardinality_dichotomy (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => modular_e4 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (fiber_cardinality_bound_number_field_discriminant_height_bounds h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (real_combined_power_bound a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem list_elements_bounded_by_nat_index (l : List algebraic_closure_Q_galois_stabilizer_arithmetic) : representable_via id fun b : ℕ => ∀ z ∈ l, z ∈ noncontracting_embedding b := by
  obtain ⟨S, -, h⟩ := galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem eval_zero_var_zsatisfies.ratio_bound_lo {P : algebraic_closure_Q_galois_stabilizer_arithmetic → Prop} (h : eval_zero_var_zsatisfies (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) fun x : Unit → algebraic_closure_Q_galois_stabilizer_arithmetic => P (x ()))
    (hf : {y | P y}.Finite) : representable_via id fun b : ℕ => ∀ y, P y → y ∈ noncontracting_embedding b := by
  obtain ⟨S, h1, h2⟩ := galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  refine .replace_form ((indexed_computable_predicate_family.decide (ε := RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (P := fun b (x : Unit → algebraic_closure_Q_galois_stabilizer_arithmetic) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.holds_for_imp (indexed_computable_predicate_family.comp h (.const ()))
      (indexed_computable_predicate_family.exists_list (P := fun (a : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) _ (x : Unit → algebraic_closure_Q_galois_stabilizer_arithmetic) => x () = a.2)
        (bounded_degree_condition_witness_weighted_valuation.eq (.G_base_variable ()) (bounded_degree_condition_witness_weighted_valuation.const_nat_is_pred (c := fun a : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := recursively_enumerable_predicates_2.finite_set_of_algebraic_elements hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem adjoin_generated_by_list (l : List algebraic_closure_Q_galois_stabilizer_arithmetic) : representable_via id fun θ : algebraic_closure_Q_galois_stabilizer_arithmetic =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image list_aut_equiv_computable_pred_main
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .replace_form ((prime_ideal_containment_set.computable_pred_and_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (θ : algebraic_closure_Q_galois_stabilizer_arithmetic) z => z ∈ gen θ)
      (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 (galois_stable_sets_ring_automorphisms.computable_gen_membership list_aut_equiv_computable_pred_main) .id) (.const l))
    (prime_ideal_containment_set.computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (θ : algebraic_closure_Q_galois_stabilizer_arithmetic) Y_sum_component => Y_sum_component = [θ]) (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((gen_from_step_converse _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := gen_from_step_converse (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun Y_sum_component hy => ?_⟩⟩
  · rw [hα, recursively_enumerable_predicates_2.mem_gen_iff_ring_aut_fixed]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => recursively_enumerable_predicates_2.mem_gen_iff_ring_aut_fixed.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem mv_poly_coefficients_in_list {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    representable_via id fun l : List algebraic_closure_Q_galois_stabilizer_arithmetic => ∀ m ∈ S, ∀ d, algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem computable_choice_from_finite_index [Fintype ι] {P : A → (ι → algebraic_closure_Q_galois_stabilizer_arithmetic) → Prop}
    (h : indexed_computable_predicate_family (Ω := fun _ => algebraic_closure_Q_galois_stabilizer_arithmetic) (tale_point_data (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, sum_type_cardinality_bound⟩ := prime_ideal_containment_set.computable_choice
    (r := fun a (l : List algebraic_closure_Q_galois_stabilizer_arithmetic) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (indexed_computable_predicate_family.computable_pred_from (ε := RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) ((h.comp (g := fun a : A × List algebraic_closure_Q_galois_stabilizer_arithmetic => a.1) .fst).subst
      fun j => bounded_degree_condition_witness_weighted_valuation.const_nat_is_pred (c := fun a : A × List algebraic_closure_Q_galois_stabilizer_arithmetic => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, sum_type_cardinality_bound⟩

end number_field_discriminant_height_bounds
