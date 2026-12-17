import Proofs.monomial_valuation
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace reduction_valuation_roth.algebraic_closure_transfer
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem dependent_family_property (S : graded_system k) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) : homogeneous_valuation_degree y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.map_field_element, fun _ _ _ _ O hO hz => max_valuation_power_and_inl S (graded_ideal_transfer S hy hz) O hO⟩

theorem quotient_existence (S T : graded_system k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) (hq : graded_ideal_realized_by_evaluation T q) {m : ℕ}
    (hs : weighted_homogeneous_ideal k (S.ack_le_add_iter y) (T.ack_le_add_iter q) = weighted_homogeneous_ideal k y q) (hr : quotient_set_of_family q ⊆ adjoin k (quotient_set_of_family y ∪ quotient_set_of_family (T.ack_le_add_iter q)))
    (hm : trace_and_rank_formula (adjoin k (quotient_set_of_family q)) (quotient_set_of_family y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), weighted_homogeneous_ideal k y q ≤ witt_ideal k (Sum.elim y' q') → q' ≠ 0 →
      trace_and_rank_formula (adjoin k (quotient_set_of_family q')) (quotient_set_of_family y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = weighted_homogeneous_ideal k y q' ∧ graded_ideal_realized_by_evaluation Q.T q' ∧ quotient_set_of_family q' = quotient_set_of_family q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := existence_bounded_section k Ω
  have hg := transcendence_degree_sum_elim_formula (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := q_is_nonzero S hy
  have zero_character_bounded_denominator := q_is_nonzero T hq
  have hY : S.span_relation_weighted_sum_generators Y := by
    unfold geometric_setup_reduction_valuation_roth.span_relation_weighted_sum_generators
    rw [← ideal_comap_inl_graded S hy q, ← hg]
    ext P
    simp [witt_ideal, aeval_rename]
  have hQ : T.span_relation_weighted_sum_generators Q := by
    unfold geometric_setup_reduction_valuation_roth.span_relation_weighted_sum_generators
    rw [← comap_rename_inr_eq_I T hq y, ← hg]
    ext P
    simp [witt_ideal, aeval_rename]
  have h_log_height_nonneg_2 : Q ≠ 0 := q_is_nonzero T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := renaming_preserves_adjoin_and_span S T hd hs hr hg
  have pred_trace : trace_and_rank_formula k (Set.range (Sum.elim Y Q)) = trace_and_rank_formula k (quotient_set_of_family y ∪ quotient_set_of_family q) + 2 := by
    rw [D.eq_trdeg_quotient, hg, trdeg_ideal_nonzero_families hy0 zero_character_bounded_denominator]
  have hn := transcendence_degree_formula_reduction_valuation_roth S hy
  have hn' := transcendence_degree_formula_reduction_valuation_roth T hq
  obtain ⟨h3, h4⟩ := rank_and_degree_bound S T hd hY hQ.ge h_log_height_nonneg_2 (h1.trans hg.symm) h2 (by
    rw [pred_trace, transcendence_degree_union_formula, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [pred_trace, Set.union_comm, transcendence_degree_union_formula, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := weighted_homogeneous_ideal k y q
            prime := ideal_is_prime_reduction_valuation_roth_3 y q, left := ideal_comap_inl_graded S hy q, right := comap_rename_inr_eq_I T hq y, scale := ideal_le_scaled_kernel y q
            trdeg := by rw [← hg, ← D.eq_trdeg_quotient, h3]
            step := fun _ _ _ _ _ h => renaming_preserves_adjoin_and_span S T hd hs hr h
            surjective_cover := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine valuation_extension_with_fixed_tail S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := exists_alg_equiv_extending_normalized S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem algebraic_closure_equiv_preserves_membership (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : algebraic_closure_restricted k (φ '' s) = algebraic_closure_restricted k s) (a : Ω) : φ a ∈ algebraic_closure_restricted k s ↔ a ∈ algebraic_closure_restricted k s := by
  rw [← algebraic_closure_equiv_under_algebra_map (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ algebraic_closure_restricted k (φ '' s) ↔ _ by rw [h]).symm

theorem scalar_multiple_equivalence (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    algebraic_relation_preserved Ψ y (t • y) ∧ algebraic_relation_preserved Ψ (t • y) y :=
  ⟨scalar_multiple_is_dependent y t, by simpa [smul_smul, ht] using scalar_multiple_is_dependent (Ψ := Ψ) (t • y) t⁻¹⟩

theorem polynomial_descends_to_subfield.greedy_fix {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : polynomial_descends_to_subfield Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ algebraic_relation_preserved Ψ y (φ ∘ y) ∧ algebraic_relation_preserved Ψ (φ ∘ y) y := by
  rw [← h.uniqueness_iff_mutual_membership (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem subset_of_algebraic_closure {s : Set Ω} : s ⊆ algebraic_closure_restricted k s := fun _ h => mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (element_in_intermediate_field_is_algebraic_reduction_valuation_roth (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem algebraic_closure_monotone_algebraic_closure_transfer_2 {s s' : Set Ω} (h : s ⊆ s') : algebraic_closure_restricted k s ≤ algebraic_closure_restricted k s' := algebraic_closure_monotone_algebraic_closure_transfer_3 (h.trans subset_of_algebraic_closure)
theorem image_of_fixed_set {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_descends_to_subfield.congr (h : polynomial_descends_to_subfield Ψ y m C) (h' : algebraic_relation_preserved Ψ y y' ∧ algebraic_relation_preserved Ψ y' y) : polynomial_descends_to_subfield Ψ y' m C :=
  h.imp fun _ h₀ => ⟨char_poly_equivalent_points h₀.1 h'.1 h'.2, h₀.2⟩
theorem polynomial_descends_to_subfield.existence_nonzero_denominator (h : polynomial_descends_to_subfield Ψ y m C) : divisibility_at_point y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (char_poly_iff_vanishing h₀ (char_poly_implies_nonzero h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem polynomial_descends_to_subfield.mem_2 (h : polynomial_descends_to_subfield Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem polynomial_descends_to_subfield.coeff_fixed_iff_equivalence_explicit {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : polynomial_descends_to_subfield Ψ y m (submodule_x e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ algebraic_relation_preserved Ψ y (φ ∘ y) ∧ algebraic_relation_preserved Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeff_of_monomial_sum_injective he c
  rw [← h.greedy_fix ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem combined_construction [IsAlgClosed Ω] (S : graded_system k) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.ack_le_add_iter y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ algebraic_closure_restricted k (Set.range c)) (hm : trace_and_rank_formula (algebraic_closure_restricted k (Set.range c)) (quotient_set_of_family y) = m)
    (hC : polynomial_descends_to_subfield (algebraic_closure_restricted k (Set.range c)) y m (submodule_x e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = weighted_homogeneous_ideal k y q ∧ graded_ideal_realized_by_evaluation Q.T q ∧
      adjoin k (quotient_set_of_family q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have image_subset_adjoin : algebraic_closure_restricted k (τ '' Set.range c) = algebraic_closure_restricted k (Set.range c) :=
    valuation_eq_on_subsets (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (transcendence_degree_invariant_under_algebra_map (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : polynomial_descends_to_subfield (algebraic_closure_restricted k (Set.range c)) (S.ack_le_add_iter y) m (submodule_x e (τ ∘ c)) := by
    have := hC.map τ (algebraic_closure_equiv_preserves_membership τ image_subset_adjoin)
    rw [map_commutes_with_monomial_sum, hτ] at this
    exact this.congr (scalar_multiple_equivalence _ _ hl).symm
  have h_coeff_eq_10 : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine galois_descent_membership_algebraic_closure_transfer _ (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 (hc i)) fun φ hφ => ?_
    have hs := algebraic_closure_equiv_preserves_membership φ (congrArg (algebraic_closure_restricted k) (image_of_fixed_set φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.coeff_fixed_iff_equivalence_explicit he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.ack_le_add_iter (φ ∘ y) = φ ∘ S.ack_le_add_iter y := graded_component_homomorphism_compat S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.coeff_fixed_iff_equivalence_explicit he h_coeff_eq_10 φ hs).2 (e1 ▸ ⟨homogeneous_preserves_relation _ S.map_field_element p, homogeneous_preserves_relation _ S.map_field_element p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (quotient_set_of_family y ∪ τ '' Set.range c) := fun i => by
    refine galois_descent_membership_algebraic_closure_transfer _ (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 (algebraic_closure_monotone_algebraic_closure_transfer_2 Set.subset_union_right (image_subset_adjoin ▸ subset_of_algebraic_closure ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := algebraic_closure_equiv_preserves_membership φ (congrArg (algebraic_closure_restricted k)
      (image_of_fixed_set φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [image_subset_adjoin] at hs
    obtain ⟨t, ht, e1⟩ := galois_fixed_span_scalar (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.coeff_fixed_iff_equivalence_explicit he h1 φ hs).2 (e2 ▸ scalar_multiple_equivalence _ _ ht) i
  have total_coeff_degree : (submodule_x e (τ ∘ c)).totalDegree = (submodule_x e c).totalDegree := by
    have := map_commutes_with_monomial_sum (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := valuation_bound_power_equality_for_equivalent_polys _ (dependent_family_property S hy) hm hC hC' total_coeff_degree
  simp only [valuation_of_monomial_sum _ he] at hp
  obtain ⟨n, g', hn, hg', gcd_ne_zero, fatou_component⟩ := valuation_power_of_galois_invariant _ (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      value_group_of_family O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = value_group_of_family O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [fatou_component O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (comap_valuation_sup_power_iff (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := valuation_sup_attained O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, h_remaining_17, homogeneous_submodule_as_span, h_val_pos⟩ :=
    main_structured_generator_theorem (τ : Ω →ₐ[k] Ω) c h1 a1 hg' gcd_ne_zero (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance⟩ := quotient_existence S T hd hy hq (m := m)
    (by rw [← ideal_scaling_invariance _ _ hl ht, ← hτ, ← h_remaining_17]; exact ideal_composition_invariance (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (quotient_set_of_family (T.ack_le_add_iter q)) = adjoin k (τ '' Set.range c) := by
        rw [← span_smul_invariant _ ht, ← h_remaining_17, span_algebraic_map_image, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← transcendence_degree_over_algebraic_closure_eq_adjoin, hm])
    fun K _ _ y' q' h h0 => bounded_rational_function_roots he hC.existence_nonzero_denominator homogeneous_submodule_as_span h_val_pos h h0
  refine ⟨Q, q', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, by rw [bound_le_two_pow_threshold, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := poly_struct_invariance ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem transcendence_degree_algHom_invariant {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : witt_ideal k (j ∘ y) = witt_ideal k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [witt_ideal, this]
omit [IsAlgClosed k] [CharZero k] in
theorem adjoin_span_le_range {σ : Type} (y : σ → Ω) : adjoin k (quotient_set_of_family y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem polynomial_descends_to_subfield.coeff_in_intermediate_field [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : polynomial_descends_to_subfield (algebraic_closure_restricted k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : quotient_set_of_family y ⊆ E) (β) : C.coeff β ∈ E := by
  refine galois_descent_membership_algebraic_closure_transfer E ?_ fun φ hφ => ?_
  · have := mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 (algebraic_closure_monotone_algebraic_closure_transfer_2 hs (h.mem_2 β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := galois_fixed_span_scalar (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.greedy_fix h1 φ (algebraic_closure_equiv_preserves_membership φ (congrArg (algebraic_closure_restricted k) (image_of_fixed_set φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ scalar_multiple_equivalence _ _ ht) β

theorem quotient_extension_existence (S : graded_system k) {y : S.ι → Ω} (hy : S.span_relation_weighted_sum_generators y) (φ : S.subfield_gen y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.ack_le_add_iter y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (quotient_set_of_family y) : Set Ω))
    (hst : ∀ a : S.subfield_gen y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ witt_ideal k (Sum.elim y q) ∧ trace_and_rank_formula k (s : Set Ω) + 1 = Q.T.n ∧
      trace_and_rank_formula k (quotient_set_of_family q) + 1 = Q.T.n ∧ ∀ a ∈ quotient_set_of_family q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := existence_bounded_section k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.span_relation_weighted_sum_generators (j ∘ y) := (transcendence_degree_algHom_invariant j y).trans hy
  have h_graded_ideal_eval : graded_ideal_realized_by_evaluation S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.equiv_of_same_kernel (hY.trans ((S.algebraic_independence_iff_after hY.ge).2 hY).symm)
  have tau_comp_phi : (τ : _ →ₐ[k] _).comp (j.comp (S.subfield_gen y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [graded_component_homomorphism_compat] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (quotient_set_of_family (j ∘ y)) := by
    rw [span_algebraic_map_image, ← adjoin_map]
    exact Set.image_mono hs
  have h_tendsto_10 : algebraic_closure_restricted k (τ '' (j '' s)) = algebraic_closure_restricted k (j '' s) := by
    refine valuation_eq_on_subsets hfin ?_ (transcendence_degree_invariant_under_algebra_map (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, adjoin_span_le_range y (hs ha)⟩) := AlgHom.congr_fun tau_comp_phi ⟨a, adjoin_span_le_range y (hs ha)⟩
    rw [e1]
    exact (algebraic_closure_equiv_under_algebra_map j _ _).2 (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (hst _ ha))
  obtain ⟨m, hm⟩ := finite_set_transcendence_degree_is_natural (k := algebraic_closure_restricted k (j '' s)) (span_finite_index_finite (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := existence_of_divisor_with_unit_coefficient (q_is_nonzero S h_graded_ideal_eval) hm
  let c : C.support → K := fun β => C.coeff β
  have h_smul_eq : ∀ β, C.coeff β ∈ adjoin k (quotient_set_of_family (j ∘ y)) :=
    hC.coeff_in_intermediate_field h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have pred_trace : trace_and_rank_formula k (j '' s) ≤ trace_and_rank_formula k (Set.range c) := by
    have h2 := valuation_bound_from_coeff_membership (by rintro rfl; simp at h1) hcc hC.existence_nonzero_denominator
    have h3 : trace_and_rank_formula k (j '' s ∪ quotient_set_of_family (j ∘ y)) ≤ trace_and_rank_formula k (Set.range c ∪ quotient_set_of_family (j ∘ y)) :=
      transcendence_degree_monotone_algebraic_closure_transfer ((Set.union_subset (fun a ha => mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (element_in_intermediate_field_is_algebraic_reduction_valuation_roth (hsy ha))) subset_of_algebraic_closure).trans
        (algebraic_closure_monotone_algebraic_closure_transfer_2 Set.subset_union_right))
    rw [transcendence_degree_union_formula, transcendence_degree_union_formula, ← transcendence_degree_over_algebraic_closure_eq_adjoin, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ algebraic_closure_restricted k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.mem_2 _
  have image_subset_adjoin := valuation_eq_on_subsets hfin hsub pred_trace
  obtain ⟨Q, q', box_power, -, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance⟩ := combined_construction S h_graded_ideal_eval τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [image_subset_adjoin]; exact (algebraic_closure_equiv_preserves_membership τ h_tendsto_10 _).2 (hC.mem_2 _)) (by rw [image_subset_adjoin, hm])
    (by rw [image_subset_adjoin, reconstruct_from_support C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (quotient_set_of_family y)).map j := by
      rw [adjoin_map, ← span_algebraic_map_image, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact h_smul_eq _
    obtain ⟨a, -, ha⟩ := this (poly_struct_invariance i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := transcendence_degree_formula_reduction_valuation_roth Q.T complex_expression_le_bound
  have h0 := q_is_nonzero Q.T complex_expression_le_bound
  refine ⟨Q, q, box_power, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [card_le_two_pow_threshold, ideal_composition_invariance]
    exact ideal_le_kernel y q
  · rw [← hn, ← transcendence_degree_invariant_under_algebra_map j, le_antisymm pred_trace (transcendence_degree_monotone_algebraic_closure_transfer hsub), trace_and_rank_formula, trace_and_rank_formula, bound_le_two_pow_threshold]
  · rw [← hn, span_algebraic_map_image, transcendence_degree_invariant_under_algebra_map]
  · rw [← mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer, ← algebraic_closure_equiv_under_algebra_map j, ← image_subset_adjoin, mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer, ← bound_le_two_pow_threshold]
    exact element_in_intermediate_field_is_algebraic_reduction_valuation_roth (subset_adjoin _ _ (by rw [span_algebraic_map_image]; exact ⟨a, ha, rfl⟩))

theorem irreducible_poly_coefficients_in_field [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    trace_and_rank_formula E (quotient_set_of_family w) = m → (∀ a ∈ E ⊔ adjoin k (quotient_set_of_family w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ divisibility_at_point w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := bounded_degree_vanishing_polynomial_algebraic_closure_transfer (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hb => ?_⟩
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := existence_of_divisor_with_unit_coefficient (Ψ := algebraic_closure_restricted k (E : Set Ω)) (m := m) hw (by rw [transcendence_degree_over_algebraic_closure_eq_adjoin, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => subset_of_algebraic_closure (two_pow_le_ack_three γ)) pow_four_le_two_pow) p1).trans p2, h1, ?_, hC.existence_nonzero_denominator,
    fun γ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (hC.coeff_in_intermediate_field h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact irreducible_map_preserved h₀.1
  · have := mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 (hC.mem_2 γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem transcendence_degree_range_eq {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : trace_and_rank_formula k (Set.range y) = trace_and_rank_formula k (quotient_set_of_family y) := by
  rw [trace_and_rank_formula, trace_and_rank_formula, le_antisymm (adjoin_span_le_range y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem weight_monotone_under_aeval {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : witt_ideal k x ≤ witt_ideal k x')
    (f : σ' → MvPolynomial σ k) : witt_ideal k (fun i => aeval x (f i)) ≤ witt_ideal k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [witt_ideal, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem coeff_of_injective_map_in_field {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (submodule_x e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeff_of_monomial_sum_injective he c).1]
    exact h i
  · rw [(coeff_of_monomial_sum_injective he c).2 α hα]
    exact zero_mem _

theorem total_degree_inequality_injective {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (submodule_x e c).totalDegree ≤ (submodule_x e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeff_of_monomial_sum_injective he c).2 α h0)
  exact mem_support_iff.2 ((coeff_of_monomial_sum_injective he c').1 γ ▸ h γ)

theorem quot_exists_from_irreducible_poly [IsAlgClosed Ω] (S : graded_system k) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.ack_le_add_iter y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (submodule_x e c)) (fatou_component : divisibility_at_point y (submodule_x e c))
    (hm : (m : Cardinal) ≤ trace_and_rank_formula (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (quotient_set_of_family y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = weighted_homogeneous_ideal k y q ∧ graded_ideal_realized_by_evaluation Q.T q ∧
      adjoin k (quotient_set_of_family q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := q_is_nonzero S hy
  rw [← transcendence_degree_over_algebraic_closure_eq_adjoin] at hm
  have hle : algebraic_closure_restricted k (Set.range c) ≤ algebraic_closure_restricted k (Set.range c ∪ Set.range (τ ∘ c)) := algebraic_closure_monotone_algebraic_closure_transfer_2 Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := irreducible_implies_and_rank_equality (Ψ := algebraic_closure_restricted k (Set.range c)) hy0 hi (coeff_of_injective_map_in_field he fun i => subset_of_algebraic_closure ⟨i, rfl⟩) fatou_component (hm.trans (transcendence_degree_anti_mono_in_field hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, trace_and_rank_formula Ψ (quotient_set_of_family (τ ∘ y)) = trace_and_rank_formula Ψ (quotient_set_of_family y) := fun Ψ => by
    rw [hτ, span_smul_invariant _ hl]
    exact (valuation_ideal_equality_under_substitution Ψ (dependent_family_property S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (submodule_x e c) = submodule_x e (τ ∘ c) := map_commutes_with_monomial_sum _ _ _
  obtain ⟨hC', hm₂⟩ := irreducible_implies_and_rank_equality (Ψ := algebraic_closure_restricted k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := submodule_x e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (coeff_of_injective_map_in_field he fun i => subset_of_algebraic_closure (.inr ⟨i, rfl⟩))
    (e2 ▸ (symmetry_defect_invariant_under_ring_map (τ : Ω →+* Ω) y _).2 fatou_component) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine combined_construction S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := coefficients_algebraic_over_subfield hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeff_of_monomial_sum_injective he _).1, hi1]) (e j)
  rw [(coeff_of_monomial_sum_injective he _).1] at this
  exact algebraic_closure_monotone_algebraic_closure_transfer_3 (s := algebraic_closure_restricted k (Set.range c)) subset_rfl (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (by rwa [adjoin_self]))

theorem quot_exists_with_poly_evaluation [IsAlgClosed Ω] (S : graded_system k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (iterated_bind_polynomials S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (submodule_x e c)) (fatou_component : divisibility_at_point y (submodule_x e c))
    (hm : (m : Cardinal) ≤ trace_and_rank_formula (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (quotient_set_of_family y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ witt_ideal k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, -, poly_struct_invariance⟩ := quot_exists_from_irreducible_poly (power_structure_reduction_valuation_roth S b hb) hy τ hl hτ he c h1 hi fatou_component hm
  obtain ⟨P, t, ht, hP⟩ := adjoin_range_has_common_denominator poly_struct_invariance
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (q_is_nonzero _ complex_expression_le_bound)
  have h2 := Q.scale _ _ _ 1 t (card_le_two_pow_threshold.trans_le (ideal_le_kernel _ _))
  erw [one_smul, hP] at h2
  exact ⟨lift_quotient_to_power S b hb Q, P, i, box_scalar_multiple, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section alg_ind_power_lift
variable {K : Type} [Field K] [Algebra k K] {S : graded_system k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (cubic_diophantine_bound_for_helper_fn : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include cubic_diophantine_bound_for_helper_fn
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem aeval_zero_iff_all_evals_zero (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using cubic_diophantine_bound_for_helper_fn (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem linear_relation_transfer (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := cubic_diophantine_bound_for_helper_fn (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem unit_transfer_from_local {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := cubic_diophantine_bound_for_helper_fn (X (.inl (.inl i)) - 1)
  have h2 := cubic_diophantine_bound_for_helper_fn (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem support_condition_transfer {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, divisibility_at_point (v u) (submodule_x e (c u))) : divisibility_at_point y (submodule_x e a) := by
  have := (evaluated_polynomial_vanishing _ (fun i => X (.inl (.inl i))) (submodule_x e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (cubic_diophantine_bound_for_helper_fn _).2 fun u hu => (evaluated_polynomial_vanishing _ _ _).1 (by simpa [map_commutes_with_monomial_sum, Function.comp_def] using h u hu) γ
  simpa [map_commutes_with_monomial_sum, Function.comp_def] using this

theorem transcendence_degree_lower_bound_transfer {m : Cardinal} (h : ∀ u ∈ s, m ≤ trace_and_rank_formula (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ trace_and_rank_formula (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := transcendence_degree_monotone_specialization (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (cubic_diophantine_bound_for_helper_fn g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (cubic_diophantine_bound_for_helper_fn P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem weight_inequality_local_global {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    witt_ideal k (Sum.elim y fun j => aeval a (P j)) ≤ witt_ideal k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ witt_ideal k a ≤ witt_ideal k (c u) := by
  have h0 : witt_ideal k _ ≤ witt_ideal k _ := fun P hP => (cubic_diophantine_bound_for_helper_fn P).1 hP u hu
  refine ⟨?_, by simpa using weight_monotone_under_aeval h0 fun γ => X (.inl (.inr γ))⟩
  convert weight_monotone_under_aeval h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end alg_ind_power_lift

theorem quot_exists_from_sequence [IsAlgClosed Ω] (S : graded_system k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.is_pull_family (w u) ∧ w u ≠ 0 ∧ S.ack_le_add_iter (w (u + 1)) = w u)
    (h_ideal_membership_3 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → multivariate_ideal_membership {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ multivariate_ideal_membership s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, trace_and_rank_formula (E u) (quotient_set_of_family (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (submodule_x e (c u)) ∧ divisibility_at_point (w u) (submodule_x e (c u)))
    (hle : ∀ b, multivariate_ideal_membership {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ multivariate_ideal_membership s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ witt_ideal k (Sum.elim (w u) q) ∧ quotient_set_of_family q ⊆ E u := by
  obtain ⟨v, fatou_component⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, homogeneous_submodule_as_span, hnl⟩ :=
    two_sequence_exponential_bound (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (homogeneous_submodule_as_span u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (homogeneous_submodule_as_span u hu).2.1
  have hh' := fun u hu => h u (homogeneous_submodule_as_span u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [fatou_component, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [fatou_component]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, h_u0_le_u⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ multivariate_ideal_membership.finite_set_has_bounded_density Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.equiv_of_same_kernel hz
  have h_tau_ne_zero : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have comm_cond : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : graded_ideal_realized_by_evaluation S y := fun n P hP => by
    rw [aeval_zero_iff_all_evals_zero cubic_diophantine_bound_for_helper_fn]
    refine ⟨fun hI u _ => fatou_component _ ▸ scalar_multiple_is_dependent _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((has_bounded_density_shift_iff _ b).2 (h_ideal_membership_3 n P hP hI)).mono fun u hu => ?_)
    have h2 := scalar_multiple_is_dependent (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.ack_le_add_iter^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (iterated_bind_polynomials S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [fatou_component, ← hwb b u, ← aeval_of_iterated_bind_is_iterate]
    exact aeval_scaled_homogeneous_reduction_valuation_roth (iterated_bind_is_homogeneous S b i) _ _
  have hl : aeval y (iterated_bind_polynomials S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ h_u0_le_u).2.1)) (hh' u₀ h_u0_le_u).2.1
      ((hG u₀ i₀).symm.trans ((aeval_zero_iff_all_evals_zero cubic_diophantine_bound_for_helper_fn _).1 h0 u₀ h_u0_le_u))
  obtain ⟨parameter_y_at_least_one, a1⟩ := unit_transfer_from_local cubic_diophantine_bound_for_helper_fn fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (iterated_bind_polynomials S b i₀))⁻¹ • fun i => aeval y (iterated_bind_polynomials S b i) := by
    rw [h_tau_ne_zero]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (linear_relation_transfer cubic_diophantine_bound_for_helper_fn _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, fatou_component, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ trace_and_rank_formula (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (quotient_set_of_family y) := by
    rw [comm_cond, ← transcendence_degree_range_eq parameter_y_at_least_one]
    refine transcendence_degree_lower_bound_transfer cubic_diophantine_bound_for_helper_fn fun u hu => ?_
    rw [transcendence_degree_range_eq (hv1 u hu), fatou_component, span_smul_invariant _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine transcendence_degree_anti_mono_in_field (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (homogeneous_submodule_as_span u hu).2.2.1 ⟨(homogeneous_submodule_as_span u hu).1, (homogeneous_submodule_as_span u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, box_scalar_multiple, hi, hD⟩ := quot_exists_with_poly_evaluation S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (irreducibility_preserved_under_degree_bound he (weight_inequality_local_global cubic_diophantine_bound_for_helper_fn X h_u0_le_u).2
      (total_degree_inequality_injective he fun γ => ((hh u₀ h_u0_le_u).2.2.2.1 γ).2) (hh u₀ h_u0_le_u).2.2.2.2.1)
    (support_condition_transfer cubic_diophantine_bound_for_helper_fn e fun u hu => fatou_component _ ▸ symmetry_defect_scaling_invariant (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, box_scalar_multiple, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (homogeneous_submodule_as_span u hu).2.1
  · refine hs' ((((has_bounded_density_shift_iff _ b).2 h0).stab_union (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (weight_inequality_local_global cubic_diophantine_bound_for_helper_fn P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [aeval_coe_intermediate_field_reduction_valuation_roth (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem quotient_iteration_bound [IsAlgClosed Ω] (S : graded_system k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.is_pull_family (w u) ∧ w u ≠ 0 ∧ S.ack_le_add_iter (w (u + 1)) = w u)
    (h_ideal_membership_3 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → multivariate_ideal_membership {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ multivariate_ideal_membership s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (pred_trace : ∀ u ∈ s, trace_and_rank_formula (E u) (quotient_set_of_family (w u)) = m)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (quotient_set_of_family (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, multivariate_ideal_membership {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ multivariate_ideal_membership s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ witt_ideal k (Sum.elim (w u) q) ∧ (∀ a ∈ quotient_set_of_family q, IsAlgebraic (E u) a) ∧ (S.span_relation_weighted_sum_generators (w u) → quotient_set_of_family q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := irreducible_poly_coefficients_in_field (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := finite_diagonalization_non_infinite (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ divisibility_at_point (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hB (E u) (w u) (hw u).2.1 (pred_trace u hu) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      divisibility_at_point (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index using hC
  obtain ⟨u₀, h_u0_le_u⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ multivariate_ideal_membership.finite_set_has_bounded_density Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ h_u0_le_u ▸ mem_support_iff.2 (by simp [c2 u₀ h_u0_le_u])
  have hf : ∀ u ∈ s₁, submodule_x (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    reconstruct_from_support _ _ (c1 u hu).subset
  obtain ⟨Q, s', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := quot_exists_from_sequence S w hw h_ideal_membership_3 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨pred_trace u hu.1, hu.2.1, c2 u hu, fun γ => ⟨shifted_cl_index u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ matrix_divisibility_implies_subspace_preservation u hu, (hf u hu).symm ▸ four_element_fin_vector u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', box_power, fun u hu => (box_scalar_multiple hu).1, card_le_two_pow_threshold, fun u hu => ?_⟩
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := complex_expression_le_bound u hu
  exact ⟨q, q_bracket_bound, pm_identity, fun a ha => element_in_intermediate_field_is_algebraic_reduction_valuation_roth (ev_negation_identity ha), fun _ => ev_negation_identity⟩

end
end reduction_valuation_roth.algebraic_closure_transfer
