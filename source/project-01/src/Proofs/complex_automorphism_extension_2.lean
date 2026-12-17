module
public import Proofs.valuation_extension_complex
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
namespace complex_automorphism_extension
open Cardinal Polynomial IntermediateField

theorem extend_transcendence_basis_isomorphism (A A' : IntermediateField ℚ ℂ) (φ : A ≃ₐ[ℚ] A') {ι κ : Type} (v : ι → ℂ) (w : κ → ℂ)
    (ratio_le_sum_cross : IsTranscendenceBasis A v) (hw : IsTranscendenceBasis A' w) (e : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l) := by
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v ratio_le_sum_cross
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let ψ : Algebra.adjoin A (Set.range v) ≃+* Algebra.adjoin A' (Set.range w) :=
    ratio_le_sum_cross.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.renameEquiv A e).toRingEquiv.trans
      ((MvPolynomial.mapEquiv κ φ.toRingEquiv).trans hw.1.aevalEquiv.toRingEquiv))
  let σ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ ψ
  refine ⟨σ₀, fun x => ?_, fun l => ?_⟩
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ (algebraMap A _ x)
    have h1 : ψ (algebraMap A _ x) = algebraMap A' _ (φ x) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq]
      exact hw.1.aevalEquiv.commutes _
    rw [h1] at h
    exact h
  · have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
    have hX : ratio_le_sum_cross.1.aevalEquiv.symm ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = MvPolynomial.X l := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      exact (ratio_le_sum_cross.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _) |>.symm
    have h1 : (ψ ⟨v l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : ℂ) = w (e l) := by
      simp only [ψ, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, hX,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]
      exact (hw.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
    exact h.trans h1

def algHom_equiv_fieldRange {X : Type} [Field X] [Algebra ℚ X] (j : X →ₐ[ℚ] ℂ) : X ≃ₐ[ℚ] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem transcendence_basis_cardinality {A : IntermediateField ℚ ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem embedding_difference_extension (B : IntermediateField ℚ ℂ) [Countable B] (j : B →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : B, σ x = j x := by
  have : Countable j.fieldRange := Countable.of_equiv B (algHom_equiv_fieldRange j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((transcendence_basis_cardinality hs).trans (transcendence_basis_cardinality ht).symm)
  obtain ⟨σ, hσ, -⟩ := extend_transcendence_basis_isomorphism B j.fieldRange (algHom_equiv_fieldRange j) _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem alt_preserves_relation (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i i' : E →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ y, σ (i y) = i' y := by
  have : Countable i.fieldRange := Countable.of_equiv E (algHom_equiv_fieldRange i).toEquiv
  obtain ⟨σ, hσ⟩ := embedding_difference_extension i.fieldRange (i'.comp (algHom_equiv_fieldRange i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (algHom_equiv_fieldRange i y)
  rw [show ((algHom_equiv_fieldRange i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem fixed_point_in_subfield (E : Type) [Field E] [Algebra ℚ E] [Countable E] (i : E →ₐ[ℚ] ℂ) (a : ℂ)
    (ha : ∀ σ : ℂ ≃+* ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  have : Countable A := Countable.of_equiv E (algHom_equiv_fieldRange i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have total_coeff_degree : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push Not at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have h_factorization_13 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := alt_preserves_relation (adjoin A {a}) ((adjoin A {a}).val : adjoin A {a} →+* ℂ).toRatAlgHom
      (j : adjoin A {a} →+* ℂ).toRatAlgHom
    have sigma_a_def : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (sigma_a_def ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, product_valuation_bound_relation_valuation_construction⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, kernel_nonzero⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push Not at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      have := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [transcendence_basis_cardinality product_valuation_bound_relation_valuation_construction, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_sigma_7, h_supported_2⟩ := extend_transcendence_basis_isomorphism A A AlgEquiv.refl _ _ product_valuation_bound_relation_valuation_construction product_valuation_bound_relation_valuation_construction
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have sigma_a_def : σ a = a₂ := by
      have h := h_supported_2 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    exact kernel_nonzero (sigma_a_def ▸ ha σ fun y => h_sigma_7 ⟨i y, hmem y⟩)

end complex_automorphism_extension

open complex_automorphism_extension in
public theorem subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_3 : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 := by
  intro B _
  refine ⟨fun j => ?_, fun z hz => ?_⟩
  · obtain ⟨σ, hσ⟩ := alt_preserves_relation B (B.subtype : B →+* ℂ).toRatAlgHom j.toRatAlgHom
    exact ⟨σ, hσ⟩
  · obtain ⟨y, rfl⟩ := fixed_point_in_subfield B (B.subtype : B →+* ℂ).toRatAlgHom z
      fun σ hσ => hz σ fun y hy => hσ ⟨y, hy⟩
    exact y.2

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
