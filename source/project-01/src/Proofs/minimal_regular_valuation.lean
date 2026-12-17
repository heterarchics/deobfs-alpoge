import Proofs.valuation_pullback_scaling
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]
  [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Field L] [Algebra k L] [transcendental_extension_class_derivation_conductor_valuation k L]

def is_regular_at_valuation_homogeneous_polynomials_3 (O : surjective_valuation_structure k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.valuation_bound_by_exp a 0
structure is_minimal_regular_neg (O : surjective_valuation_structure k Φ) (x : Φ) : Prop where
  reg : is_regular_at_valuation_homogeneous_polynomials_3 O x
  neg : O.to_fin_conversion x < 0
  min : ∀ a, is_regular_at_valuation_homogeneous_polynomials_3 O a → O.to_fin_conversion a < 0 → O.to_fin_conversion a ≤ O.to_fin_conversion x
variable {O : surjective_valuation_structure k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem regular_iff_valuation_bound (v : surjective_valuation_structure k Φ) {n : ℤ} (hn : n ≤ 0) : v.valuation_bound_by_exp a n ↔ n ≤ v.to_fin_conversion a :=
  v.le_valuation_iff_general.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem is_regular_at_valuation_homogeneous_polynomials_3.finsupp_degree_eq_sum_monomial_lemmas (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) : (degree_2 k a : ℤ) = max (-O.to_fin_conversion a) 0 := by
  rw [← finsum_neg_val_eq, finsum_eq_single _ O fun v ratio_le_sum_cross => max_eq_right (neg_nonpos.2 ((regular_iff_valuation_bound v le_rfl).1 (h v ratio_le_sum_cross)))]
theorem is_regular_at_valuation_homogeneous_polynomials_3.const (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) (h0 : 0 ≤ O.to_fin_conversion a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := transcendence_degree_positive_derivation_conductor_valuation (transcendental_iff_not_in_k.2 (not_exists.1 e))
  have h2 := h.finsupp_degree_eq_sum_monomial_lemmas
  omega
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem is_regular_at_valuation_homogeneous_polynomials_3.regular_add_scalar (h : is_regular_at_valuation_homogeneous_polynomials_3 O x) (α β : k) : is_regular_at_valuation_homogeneous_polynomials_3 O (α • x + algebraMap k Φ β) :=
  fun v ratio_le_sum_cross => ((h v ratio_le_sum_cross).smul α).add (v.algebraMap_val_nonneg β)
theorem is_minimal_regular_neg.linear_map_preserves_reduction (h : is_minimal_regular_neg O x) (ha : is_regular_at_valuation_homogeneous_polynomials_3 O a) (h1 : O.to_fin_conversion x ≤ O.to_fin_conversion a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.lattice_shift_surjection (u := a * x⁻¹) (by
    simpa using ((O.at_valuation a).mono h1).mul (O.at_valuation x⁻¹))
  have h2 := hα.mul (O.at_valuation x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, regular_iff_valuation_bound _ (by have := h.neg; omega)] at h2
  have h3 : is_regular_at_valuation_homogeneous_polynomials_3 O (a - α • x) := fun v ratio_le_sum_cross => (ha v ratio_le_sum_cross).sub_2 ((h.reg v ratio_le_sum_cross).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem is_minimal_regular_neg.regular_add_scalar (h : is_minimal_regular_neg O x) {α : k} (hα : α ≠ 0) (β : k) :
    is_minimal_regular_neg O (α • x + algebraMap k Φ β) ∧ O.to_fin_conversion (α • x + algebraMap k Φ β) = O.to_fin_conversion x := by
  have h1 := (regular_iff_valuation_bound O h.neg.le).1 (((O.at_valuation x).smul α).add ((O.algebraMap_val_nonneg β).mono h.neg.le))
  have h2 : O.to_fin_conversion (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((regular_iff_valuation_bound O le_rfl).2 (not_lt.1 n)).sub_2 (O.algebraMap_val_nonneg β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, regular_iff_valuation_bound O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.regular_add_scalar α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.regular_add_scalar α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem exists_minimal_regular_below (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) (h0 : O.to_fin_conversion a < 0) : ∃ x, is_minimal_regular_neg O x ∧ O.to_fin_conversion a ≤ O.to_fin_conversion x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, is_regular_at_valuation_homogeneous_polynomials_3 O x ∧ n < 0 ∧ O.to_fin_conversion x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem is_minimal_regular_neg.main_conclusion (h : is_minimal_regular_neg O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.to_fin_conversion x) (S : Finset (surjective_valuation_structure k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.valuation_bound_by_exp (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (ratio_le_sum_cross : v ∈ S) => v.lattice_shift_surjection (h.reg v fun e => hS (e ▸ ratio_le_sum_cross))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.regular_add_scalar one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := roots_bounded_by_polynomial_list (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v ratio_le_sum_cross => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 ratio_le_sum_cross
    exact (t1 v).2 ((v.le_valuation_iff_int h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v ratio_le_sum_cross => (t1 v).1 ratio_le_sum_cross
  rw [t2, h1.reg.finsupp_degree_eq_sum_monomial_lemmas, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem product_polynomial_coefficient_valuation (W : surjective_valuation_structure k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.valuation_bound_by_exp (ρ i) (n i)) :
    ∀ j, W.valuation_bound_by_exp ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.one_val_nonneg, W.zero_all _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine surjective_valuation_structure.valuation_bound_by_exp.sub_2 ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.zero_all _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem ramification_index_multiplicative {M : Type} [Field M] [Algebra k M] [transcendental_extension_class_derivation_conductor_valuation k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    rank_in_subset (ψ.comp φ) = rank_in_subset ψ * rank_in_subset φ := by
  obtain ⟨t, h1, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
  have h2 := valuation_ratio_le_height (k := k) ![t, 1] 0 1
  have h3 := transcendence_degree_positive_derivation_conductor_valuation h1
  have h4 := (height_map_algebra_equiv (ψ.comp φ) ![t, 1]).symm.trans (height_map_algebra_equiv ψ fun i => φ (![t, 1] i))
  rw [height_map_algebra_equiv φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem minimal_polynomial_from_regular_element (φ : E →ₐ[k] L) {O : surjective_valuation_structure k L} {x : L} (h : is_regular_at_valuation_homogeneous_polynomials_3 O x) (h0 : O.to_fin_conversion x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ rank_in_subset φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, is_regular_at_valuation_homogeneous_polynomials_3 (project_x φ O) (p.coeff j) ∧ O.to_fin_conversion x ≤ (project_x φ O).to_fin_conversion (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = rank_in_subset φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ conductor_positive_derivation_conductor_valuation φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : transcendental_extension_class_derivation_conductor_valuation k M := by
    obtain ⟨t, h1, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
    have := (essfinite_type_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, transcendental_degree_one_finite_dim ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essfinite_type_trdeg_le_one.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have phi_preserves_sum_condition : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, bounded_rational_projection_from_linear_map⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [bounded_rational_projection_from_linear_map] at e1 e2 phi_preserves_sum_condition
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => phi_preserves_sum_condition _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : surjective_valuation_structure k M) i, W.valuation_bound_by_exp (j ((minpoly E x).coeff i))
      (∑ l, if project_x (ψ l) W = O then top_index (ψ l) W * O.to_fin_conversion x else 0) := fun W i => by
    have h1 := product_polynomial_coefficient_valuation W Finset.univ ρ (fun l => if project_x (ψ l) W = O then top_index (ψ l) W * O.to_fin_conversion x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (valuation_divisibility_equiv _ _ _ _).2 (e ▸ O.at_valuation x)⟩
      · exact ⟨le_rfl, (valuation_composition_at_zero_iff _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have real_span_lie : ∀ l W, project_x (ψ l) W = O → project_x j W = project_x φ O := fun l W e => by rw [← p2 l, valuation_pullback_comp, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v ratio_le_sum_cross => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := valuation_pullback_surjective j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => ratio_le_sum_cross (real_span_lie l W e), valuation_composition_at_zero_iff] at h1
  have h1 : ∑ W ∈ lead_from_matrix j (project_x φ O), ∑ l, (if project_x (ψ l) W = O then top_index (ψ l) W * O.to_fin_conversion x else 0) ≤
      ∑ W ∈ lead_from_matrix j (project_x φ O), top_index j W * (project_x φ O).to_fin_conversion ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← primes_fiber_membership_iff.1 hW, ← valuation_pullback_formula]
      refine (regular_iff_valuation_bound W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ lead_from_matrix j (project_x φ O), (if project_x (ψ l) W = O then top_index (ψ l) W * O.to_fin_conversion x else 0) =
      rank_in_subset (ψ l) * O.to_fin_conversion x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← sum_reindex_interval_to_range (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, primes_fiber_membership_iff]
    exact ⟨fun e => e.2, fun e => ⟨real_span_lie l W e, e⟩⟩
  have h3 : ∑ l, rank_in_subset (ψ l) ≤ rank_in_subset j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← ramification_index_multiplicative, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (conductor_positive_derivation_conductor_valuation φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_reindex_interval_to_range] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (conductor_positive_derivation_conductor_valuation j))

theorem hensel_derivative_val_one_factorization (φ : E →ₐ[k] L) {O : surjective_valuation_structure k L} {x : L} {z : E} (h : is_minimal_regular_neg O x) (h' : is_minimal_regular_neg (project_x φ O) z) :
    O.to_fin_conversion x ≤ (project_x φ O).to_fin_conversion z ∧ ((project_x φ O).to_fin_conversion z ≤ O.to_fin_conversion x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ rank_in_subset φ ∧
      (m = 1 → rank_in_subset φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second, hecke_Hv_satisfies_condition⟩ := minimal_polynomial_from_regular_element φ h.reg h.neg.le
  have commutator_defect_with_ab := O.valuation_nonzero_implies_transcendental h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.to_fin_conversion x ≤ (project_x φ O).to_fin_conversion z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((hecke_Hv_satisfies_condition i).1.const (by_contra fun e => n ((hecke_Hv_satisfies_condition i).2.trans (h'.min _ (hecke_Hv_satisfies_condition i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine commutator_defect_with_ab ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at primrec2_pair_fst
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.linear_map_preserves_reduction (hecke_Hv_satisfies_condition i).1 (ge.trans (hecke_Hv_satisfies_condition i).2)
  have extended_model : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (primrec2_const_second (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.regular_add_scalar n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at primrec2_pair_fst
    simpa [eval₂_finset_sum, e] using primrec2_pair_fst
  refine ⟨_, α, β, m0, main_composite_result_height_bounds, fun e1 => ?_, rel, extended_model, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.to_fin_conversion rel
    obtain ⟨-, a2⟩ := h'.regular_add_scalar a0 (β 0)
    have a3 : ∀ w, w.to_fin_conversion x = top_index φ w * (project_x φ w).to_fin_conversion (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← valuation_pullback_formula, map_add, map_smul, φ.commutes, ← rel, surjective_valuation_structure.valuation_neg_eq_valuation_log_properties]
    have a_le_t_minus_invR_times_J_with_Q := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at a_le_t_minus_invR_times_J_with_Q
    rw [← sum_reindex_interval_to_range φ (project_x φ O), Finset.sum_eq_single_of_mem O (primes_fiber_membership_iff.2 rfl) fun w hw n => ?_]
    · exact_mod_cast a_le_t_minus_invR_times_J_with_Q
    have iterated_double_bound_ackermann_five := (regular_iff_valuation_bound w le_rfl).1 (h.reg w n)
    rw [a3, primes_fiber_membership_iff.1 hw, a2] at iterated_double_bound_ackermann_five
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (valuation_scaling_factor_pos φ w)) h'.neg) iterated_double_bound_ackermann_five.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at primrec2_pair_fst
    exact transcendental_iff_not_in_k.1 commutator_defect_with_ab c (by simpa [sub_eq_zero] using primrec2_pair_fst)

end
end height_chain_conjectures.C
