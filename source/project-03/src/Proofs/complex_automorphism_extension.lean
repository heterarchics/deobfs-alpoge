module
public import Proofs.transcendence_basis_automorphism

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace algebraic_closure_uniqueness
open Cardinal Polynomial IntermediateField

variable [Algebra dual_algebraic_closure_Q ℂ]

def algHom_equiv_fieldRange {X : Type} [Field X] [Algebra dual_algebraic_closure_Q X] (j : X →ₐ[dual_algebraic_closure_Q] ℂ) : X ≃ₐ[dual_algebraic_closure_Q] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem transcendence_basis_cardinality {A : IntermediateField dual_algebraic_closure_Q ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem embedding_difference_extension (hX : transcendence_basis_extension_property_complex_automorphism_extension_2) (B : IntermediateField dual_algebraic_closure_Q ℂ) [Countable B] (j : B →ₐ[dual_algebraic_closure_Q] ℂ) :
    ∃ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (algHom_equiv_fieldRange j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((transcendence_basis_cardinality hs).trans (transcendence_basis_cardinality ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (algHom_equiv_fieldRange j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem action_implies_relation (hX : transcendence_basis_extension_property_complex_automorphism_extension_2) (E : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [Countable E] (i i' : E →ₐ[dual_algebraic_closure_Q] ℂ) :
    ∃ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (algHom_equiv_fieldRange i).toEquiv
  obtain ⟨σ, hσ⟩ := embedding_difference_extension hX i.fieldRange (i'.comp (algHom_equiv_fieldRange i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (algHom_equiv_fieldRange i y)
  rw [show ((algHom_equiv_fieldRange i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem fixed_point_in_subfield (hX : transcendence_basis_extension_property_complex_automorphism_extension_2) (E : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [Countable E]
    (i : E →ₐ[dual_algebraic_closure_Q] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (algHom_equiv_fieldRange i).toEquiv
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
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have h_factorization_10 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := action_implies_relation hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars dual_algebraic_closure_Q) (j.restrictScalars dual_algebraic_closure_Q)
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
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [transcendence_basis_cardinality product_valuation_bound_relation_valuation_construction, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, h_sigma_6, h_supported_2⟩ := hX A A (AlgEquiv.refl) t t _ _ product_valuation_bound_relation_valuation_construction product_valuation_bound_relation_valuation_construction
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have sigma_a_def : σ a = a₂ := by
      have h := h_supported_2 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine kernel_nonzero (sigma_a_def ▸ ha σ fun y => ?_)
    exact h_sigma_6 ⟨i y, hmem y⟩

theorem main_result_conditional_complex_automorphism_extension_2 (hX : transcendence_basis_extension_property_complex_automorphism_extension_2) : dual_prop_algebraic_closure_uniqueness := by
  unfold dual_prop_algebraic_closure_uniqueness algebraic_closure_uniqueness
  intro _ E _ _ _ i
  exact ⟨fun a ha => fixed_point_in_subfield hX E i a ha, fun i' => action_implies_relation hX E i i'⟩

end algebraic_closure_uniqueness

public theorem algebraic_closure_uniqueness_unconditional : dual_prop_algebraic_closure_uniqueness :=
  algebraic_closure_uniqueness.main_result_conditional_complex_automorphism_extension_2 algebraic_closure_uniqueness.transcendence_basis_extension_automorphism

end bounded_height_framework.gaussian_theta_transformations.Dual
