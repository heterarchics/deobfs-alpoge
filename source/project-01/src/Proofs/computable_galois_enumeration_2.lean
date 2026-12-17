import Proofs.computable_choice_limit
import Proofs.padic_algcl_computability

namespace number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure

open prime_ideal_containment_set Filter

theorem filter_eventually_eval_equiv {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → algebraic_closure_Q_galois_stabilizer_arithmetic → PadicAlgCl p}
    {e : algebraic_closure_Q_galois_stabilizer_arithmetic → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : arith_formula) (s : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∀ᶠ i in F, (φ.truncation_cone_approximation p fun k => w i (s k)) ↔ φ.truncation_cone_approximation p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.arith_term_encode + 1) => h (s k)] with i hi
  exact padic_equiv_on_prefix φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem orbit_finite_under_ring_auts (xs : List algebraic_closure_Q_galois_stabilizer_arithmetic) : {Y_sum_component | ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, xs.map g = Y_sum_component}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite algebraic_closure_Q_galois_stabilizer_arithmetic).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem map_getD_commutes {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {A : Type} [Primcodable A]

theorem enumeration_exists_computable_enumeration_algebraic_closure : ∃ (c : algebraic_closure_Q_galois_stabilizer_arithmetic → ℕ) (s : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    computable_if_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [computable_ring]

theorem reducible_predicate_via_computable (h : prime_witness_computable_pred) {c : algebraic_closure_Q_galois_stabilizer_arithmetic → ℕ} {s : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (algebraic_closure_Q_galois_stabilizer_arithmetic → PadicAlgCl p) → Prop}
    (hR : arith_formula_definable fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : computably_representable fun (x : (A × List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ v => v (c x.2.1) :=
    computably_representable.G_base_variable (by fun_prop)
  have v2 : computably_representable fun (x : (A × List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ v => v (c x.2.2) :=
    computably_representable.G_base_variable (by fun_prop)
  have v3 : computably_representable fun (x : (A × List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ v => v (c (x.2.1 + x.2.2)) :=
    computably_representable.G_base_variable (by fun_prop)
  have bound_g_by_beta_J : computably_representable fun (x : (A × List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ v => v (c (x.2.1 * x.2.2)) :=
    computably_representable.G_base_variable (by fun_prop)
  have h1 := computable_pred_exists_witness h ((((computably_representable.G_base_variable (const (c 1))).eq computably_representable.one_2).holds_for_and
    (((v3.eq (v1.add v2)).holds_for_and (bound_g_by_beta_J.eq (v1.mul v2))).computable_forall_list Computable.snd)).holds_for_and
    (hR.index Computable.fst))
  refine (recursively_enumerable_predicates_2.exists_computable_B_is_repred (computable_pred_comp_computable_function_closure_5 h1.not (g := fun y : (ℕ × A) × List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v ratio_le_sum_cross using hh'
    have nat_index_eq : ∀ y : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ᶠ S : Finset (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) in
        (Ultrafilter.of (atTop : Filter (Finset (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := tendsto_bounded_family (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (ratio_le_sum_cross S).1.1)
      (fun a b => (nat_index_eq (a, b)).mono fun S hS => ((ratio_le_sum_cross S).1.2 _ hS).1)
      (fun a b => (nat_index_eq (a, b)).mono fun S hS => ((ratio_le_sum_cross S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (filter_eventually_eval_equiv (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (ratio_le_sum_cross S).2⟩

theorem computable_predicate_via_list (h : prime_witness_computable_pred) (hc : list_aut_equiv_computable_pred) {P : p_adic_family_predicate A} (hP : arith_formula_definable P)
    {xs : A → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := enumeration_exists_computable_enumeration_algebraic_closure
  have nat_index_eq : arith_formula_definable fun (y : A × List algebraic_closure_Q_galois_stabilizer_arithmetic) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List algebraic_closure_Q_galois_stabilizer_arithmetic => y.2.map c) (by fun_prop)).primcodable_congr_number_field_discriminant_height_bounds
      fun y p _ v => by simp only [map_getD_commutes h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, reducible_predicate_via_computable h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (nat_index_eq.index (id'.pair hxs))⟩
  have pair_two_eq_add := reducible_predicate_via_computable h h1 h3
    (R := fun (y : A × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) p _ w => ∀ Y_sum_component ∈ y.2, ¬ P y.1 p fun i => w (Y_sum_component.getD i 0))
    ((nat_index_eq.index (g := fun y : (A × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (y.1.1, y.2))
      (by fun_prop)).holds_for_neg.computable_forall_list Computable.snd)
  have pair_three_eq_mul : ComputablePred fun y : (ℕ × A) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) =>
      y.1.1.Prime ∧ ∀ Y_sum_component ∈ y.2, ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (xs y.1.2).map g = Y_sum_component :=
    computable_pred_and_computable_function_closure_5 (computable_pred_prime (by fun_prop))
      (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (y : (ℕ × A) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) Y_sum_component => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (xs y.1.2).map g = Y_sum_component)
        (computable_pred_comp_computable_function_closure_5 hc (g := fun z : ((ℕ × A) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (recursively_enumerable_predicates_2.redpred_exists_snd (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 pair_three_eq_mul.to_re (recursively_enumerable_predicates_2.redpred_comp_computable pair_two_eq_add
    (g := fun y : (ℕ × A) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', pair_shift x.1, fun Y_sum_component hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY Y_sum_component hy
    refine hh ⟨hp', (pair_shift x.1).comp (g : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic), ?_⟩
    simp only [map_getD_commutes (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(orbit_finite_under_ring_auts (xs x.2)).toFinset.toList, ⟨hp.out, fun Y_sum_component hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', coroot_commutes_with_other_e⟩
    obtain ⟨g, rfl⟩ := embeddings_differ_by_ring_aut e' e
    refine coroot_commutes_with_other_e ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [map_getD_commutes (map_zero g)]
    exact he

theorem finite_split_primes_bound (h : prime_witness_computable_pred) (hc : list_aut_equiv_computable_pred) : ∃ e : valuation_transfer_main, eval_witness_computable_pred e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic) × Bool) → List algebraic_closure_Q_galois_stabilizer_arithmetic, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have var_index_eq : Computable fun y : List ((ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic) × Bool) × (ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computable_list_idxOf (hxs.comp (computable_fst_computable_function_closure_5 Computable.fst)) Computable.snd)
  have nat_index_eq := computable_predicate_via_list h hc ((((computable_pred_degree_bounded h).comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 Computable.snd)) var_index_eq).iff
    (arith_formula_definable.const (computable_pred_eq_computable_function_closure_5 (snd Computable.snd) (const true)))).computable_forall_list id') hxs
  obtain ⟨e, he⟩ := limit_computable_choice (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic) e => ∃ φ : arith_formula, φ.arith_term_encode = q.1 ∧ φ.truncation_cone_approximation p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨pair_shift p⟩)
    (nat_index_eq.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [map_getD_commutes (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := tendsto_bounded_family (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : arith_formula, φ.arith_term_encode = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [filter_eventually_eval_equiv he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [arith_formula.injective_key_galois_stabilizer_arithmetic_3 (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    computable_pred_comp_computable_function_closure_5 he (g := fun x : (ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end number_field_discriminant_height_bounds.computable_enumeration_algebraic_closure

namespace number_field_discriminant_height_bounds

theorem finite_split_primes_bound [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] (h : prime_witness_computable_pred) (hc : list_aut_equiv_computable_pred) :
    ∃ e : valuation_transfer_main, eval_witness_computable_pred e :=
  computable_enumeration_algebraic_closure.finite_split_primes_bound h hc

end number_field_discriminant_height_bounds
