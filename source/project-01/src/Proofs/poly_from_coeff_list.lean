import Proofs.galois_stabilizer_godel

namespace number_field_discriminant_height_bounds.recursively_enumerable_predicates_2

open prime_ideal_containment_set Polynomial

theorem list_sum_eq_finset_sum_recursively_enumerable_predicates_3 {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List algebraic_closure_Q_galois_stabilizer_arithmetic) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def map_aeval_2 {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem dual_finsupp_coeff_eq_phi {R : Type} [Semiring R] (f : List R) (i : ℕ) : (map_aeval_2 f).coeff i = f.getD i 0 := by
  simp only [map_aeval_2, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem nat_degree_le_length_sub_one {R : Type} [Semiring R] (f : List R) : (map_aeval_2 f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [dual_finsupp_coeff_eq_phi, List.getD_eq_default _ _ (by omega)]

theorem eval_ne_zero_of_ne_zero {R : Type} [Semiring R] {f : List R} : map_aeval_2 f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← dual_finsupp_coeff_eq_phi, h, coeff_zero]
  · intro h
    ext i
    rw [dual_finsupp_coeff_eq_phi, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem poly_eval_factorization (f : List algebraic_closure_Q_galois_stabilizer_arithmetic) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : (map_aeval_2 f).eval z = ev f z := by
  simp only [map_aeval_2, ev, eval_finsetSum, eval_monomial, list_sum_eq_finset_sum_recursively_enumerable_predicates_3]

theorem eval_C_mul_prod_X_sub_C (c : algebraic_closure_Q_galois_stabilizer_arithmetic) (L : List algebraic_closure_Q_galois_stabilizer_arithmetic) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem roots_iff_ev_eq_zero {f L : List algebraic_closure_Q_galois_stabilizer_arithmetic} {c : algebraic_closure_Q_galois_stabilizer_arithmetic} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod)
    (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : map_aeval_2 f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : algebraic_closure_Q_galois_stabilizer_arithmetic)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (map_aeval_2 f) (C c * (L.map fun w => X - C w).prod)
      have := nat_degree_le_length_sub_one f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [poly_eval_factorization, eval_C_mul_prod_X_sub_C]
      exact h i (by simpa using hi)
  rw [← poly_eval_factorization, this, eval_C_mul_prod_X_sub_C]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem existence_of_good_coefficient {f : List algebraic_closure_Q_galois_stabilizer_arithmetic} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod := by
  have h0 := eval_ne_zero_of_ne_zero.2 hf
  refine ⟨((map_aeval_2 f).leadingCoeff, (map_aeval_2 f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (map_aeval_2 f)
    have := nat_degree_le_length_sub_one f
    simp only [Multiset.length_toList]
    omega
  · rw [← poly_eval_factorization, (IsAlgClosed.splits (map_aeval_2 f)).eval_eq_prod_roots]
    simp

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

@[fun_prop] theorem ev_naturality_x [computable_ring] {A : Type} [Primcodable A] {f : A → List algebraic_closure_Q_galois_stabilizer_arithmetic} {z : A → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem exists_computable_root_finder [computable_ring] : ∃ R : List algebraic_closure_Q_galois_stabilizer_arithmetic → List algebraic_closure_Q_galois_stabilizer_arithmetic, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := computable_choice (r := fun (f : List algebraic_closure_Q_galois_stabilizer_arithmetic) (x : algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod)
    (computable_pred_imp_computable_function_closure_5 (computable_pred_exists_mem_list_computable_function_closure_5 (r := fun _ (a : algebraic_closure_Q_galois_stabilizer_arithmetic) => a ≠ 0) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)).not (computable_pred_and_computable_function_closure_5 (computable_pred_nat_le_computable_function_closure_5 (by fun_prop) (by fun_prop))
        (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (y : List algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : algebraic_closure_Q_galois_stabilizer_arithmetic) - w).prod)
          (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_list_range_computable_function_closure_5 (f := fun y : List algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := existence_of_good_coefficient hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    roots_iff_ev_eq_zero (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem aeval_poly_from_int_list_eq_ev (f : List ℤ) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : aeval z (map_aeval_2 f) = ev (f.map fun a : ℤ => (a : algebraic_closure_Q_galois_stabilizer_arithmetic)) z := by
  simp only [map_aeval_2, ev, map_sum, aeval_monomial, list_sum_eq_finset_sum_recursively_enumerable_predicates_3, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem mem_algebraic_iff_exists_factorization {b : ℕ} {z : algebraic_closure_Q_galois_stabilizer_arithmetic} : z ∈ noncontracting_embedding b ↔ ∃ f ∈ list_prefixes_n (homogeneous_prime_annihilator.int_interval_list b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : algebraic_closure_Q_galois_stabilizer_arithmetic)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : map_aeval_2 ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [dual_finsupp_coeff_eq_phi]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, list_prefixes_n_mem_iff.2 ⟨by simp, ?_⟩,
      eval_ne_zero_of_ne_zero.1 (by rwa [hg]), by rw [← aeval_poly_from_int_list_eq_ev, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := list_prefixes_n_mem_iff.1 hf
    refine ⟨map_aeval_2 f, eval_ne_zero_of_ne_zero.2 h0, (nat_degree_le_length_sub_one f).trans (by omega), fun i => ?_,
      by rw [aeval_poly_from_int_list_eq_ev, h3]⟩
    rw [dual_finsupp_coeff_eq_phi]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact homogeneous_prime_annihilator.mem_bounded_set_iff_natAbs_le.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem factor_matrix_trace_bound (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ b, z ∈ noncontracting_embedding b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem finite_set_of_algebraic_elements (xs : List algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ b, ∀ z ∈ xs, z ∈ noncontracting_embedding b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := factor_matrix_trace_bound x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact bound_set_monotone (le_max_right _ _) hb'
    · exact bound_set_monotone (le_max_left _ _) (hb z hz)

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem map_append_fixed_iff (g : algebraic_closure_Q_galois_stabilizer_arithmetic → algebraic_closure_Q_galois_stabilizer_arithmetic) (fixed xs Y_sum_component : List algebraic_closure_Q_galois_stabilizer_arithmetic) :
    (fixed ++ xs).map g = fixed ++ Y_sum_component ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = Y_sum_component := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem mem_gen_iff_ring_aut_fixed {α z : algebraic_closure_Q_galois_stabilizer_arithmetic} : z ∈ gen α ↔ ∀ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g α = α → g z = z := by
  refine ⟨fun h g hg => mem_stab_iff_fixes.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end number_field_discriminant_height_bounds.recursively_enumerable_predicates_2
