import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Proofs.compatible_morphism_props

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open MvPolynomial Cardinal

theorem transcendence_basis_ring_equiv_extension {k k' L L' ι κ : Type} [Field k] [Field k']
    [Field L] [Field L'] [Algebra k L]
    [Algebra k' L'] [IsAlgClosed L] [IsAlgClosed L'] {v : ι → L} {w : κ → L'}
    (boolean_component_weight : IsTranscendenceBasis k v) (hw : IsTranscendenceBasis k' w)
    (ψ : MvPolynomial ι k ≃+* MvPolynomial κ k') :
    ∃ σ : L ≃+* L', ∀ p, σ (aeval v p) = aeval w (ψ p) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v boolean_component_weight
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  refine ⟨IsAlgClosure.equivOfEquiv L L' (boolean_component_weight.1.aevalEquiv.symm.toRingEquiv.trans
    (ψ.trans hw.1.aevalEquiv.toRingEquiv)), fun p => ?_⟩
  rw [← boolean_component_weight.1.algebraMap_aevalEquiv, ← hw.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem transcendental_shift_automorphism_galois_automorphisms_alg_closure {k L : Type} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed L] {a : L}
    (ha : Transcendental k a) :
    ∃ σ : L ≃+* L, (∀ c, σ (algebraMap k L c) = algebraMap k L c) ∧ σ a = a + 1 := by
  obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {a})
    (algebraicIndependent_unique_type_iff.mpr ha)
  let ψ : MvPolynomial t k ≃ₐ[k] MvPolynomial t k :=
    AlgEquiv.ofAlgHom (aeval fun i => X i + 1) (aeval fun i => X i - 1)
      (by ext1 i; simp) (by ext1 i; simp)
  obtain ⟨σ, hσ⟩ := transcendence_basis_ring_equiv_extension h2 h2 ψ.toRingEquiv
  refine ⟨σ, fun c => ?_, ?_⟩
  · simpa [ψ] using hσ (C c)
  · simpa [ψ] using hσ (X ⟨a, h1 rfl⟩)

theorem fixed_element_power_in_base_field {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
    (q : ℕ)
    [ExpChar k q] {a : L}
    (h : ∀ σ : L ≃+* L, (∀ c, σ (algebraMap k L c) = algebraMap k L c) → σ a = a) :
    ∃ n, a ^ q ^ n ∈ (algebraMap k L).range := by
  classical
  have ha : IsAlgebraic k a := by
    by_contra ha
    obtain ⟨σ, h1, h2⟩ := transcendental_shift_automorphism_galois_automorphisms_alg_closure ha
    rw [h σ h1] at h2
    simp at h2
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure k L) L
  have m0 := minpoly.ne_zero ha.isIntegral
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q, Polynomial.natSepDegree_eq_of_isAlgClosed L,
    Finset.card_eq_one]
  refine ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => ?_⟩⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨m0, minpoly.aeval k a⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hb
  let a' : algebraicClosure k L := ⟨a, mem_algebraicClosure_iff.2 ha⟩
  let b' : algebraicClosure k L := ⟨b, mem_algebraicClosure_iff.2 ⟨_, m0, hb.2⟩⟩
  have e : minpoly k a' = minpoly k a :=
    (minpoly.algebraMap_eq (algebraMap (algebraicClosure k L) L).injective a').symm
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := k) (x := b') (y := a')
    (Algebra.IsAlgebraic.isAlgebraic _) (by
      apply (algebraMap (algebraicClosure k L) L).injective
      rw [e, map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hb.2)
  obtain ⟨σ, hσ⟩ := transcendence_basis_ring_equiv_extension ht ht (mapEquiv t τ.toRingEquiv)
  have h1 : ∀ x : algebraicClosure k L, σ x = τ x := fun x => by simpa using hσ (C x)
  have h2 := h1 a'
  rw [hτ] at h2
  refine h2.symm.trans (h σ fun c => ?_)
  have := h1 (algebraMap k _ c)
  rwa [τ.commutes] at this

theorem isomorphism_of_alg_closed_extensions {k L L' : Type} [Field k] [Countable k] [Field L] [Field L']
    [Algebra k L]
    [Algebra k L'] [IsAlgClosed L] [IsAlgClosed L'] (h : ℵ₀ < #L) (h' : #L = #L') :
    ∃ σ : L ≃+* L', ∀ a, σ (algebraMap k L a) = algebraMap k L' a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k L'
  have c1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    mk_le_aleph0 h
  have c2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    mk_le_aleph0 (h' ▸ h)
  obtain ⟨e⟩ := Cardinal.eq.1 (c1.symm.trans (h'.trans c2))
  obtain ⟨σ, hσ⟩ := transcendence_basis_ring_equiv_extension hs ht (renameEquiv k e).toRingEquiv
  exact ⟨σ, fun a => by simpa using hσ (C a)⟩

theorem complex_automorphism_extending_embedding {L : Type} [Field L] [Countable L]
    (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  @isomorphism_of_alg_closed_extensions L ℂ ℂ _ _ _ _ f.toAlgebra g.toAlgebra _ _
    (mk_complex ▸ aleph0_lt_continuum) rfl

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem complex_automorphism_extending_embedding_v2 {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact complex_automorphism_extending_embedding f g

theorem fixed_subfield_power_frobenius {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q]
    (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := fixed_element_power_in_base_field (k := K) q (a := x) fun σ hσ => h σ fun a ha =>
    hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Complex Matrix Filter Topology FreeAbelianGroup
section
variable {k : Type} [Field k]

theorem polynomial_ring_aut_extension_to_complex [Algebra k ℂ] {s : Set ℂ} (hs : IsTranscendenceBasis k
    ((↑) : s → ℂ))
    (τ : MvPolynomial s k ≃+* MvPolynomial s k) : ∃ ψ : RingAut ℂ, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → ℂ) q) = MvPolynomial.aeval ((↑) : s → ℂ) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem extend_field_automorphism_to_complex (e : k →+* ℂ) (σ : RingAut k) :
    ∃ ψ : RingAut ℂ, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k ℂ
  obtain ⟨ψ, h⟩ := polynomial_ring_aut_extension_to_complex hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

variable [IsAlgClosed k] (e : k →+* ℂ)

theorem adjoin_membership_in_base_field {x : ℂ} (h : @IsAlgebraic k ℂ _ _ e.toAlgebra x) : x ∈ e.range :=
  let _ := e.toAlgebra
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))

theorem fixed_by_ring_auts_implies_in_range {x : ℂ} (h : ∀ ψ : RingAut ℂ, (∀ a, ψ (e a) = e a) →
    ψ x = x) : x ∈ e.range := by
  let := e.toAlgebra
  by_contra hx
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {x})
    (algebraicIndependent_unique_type_iff.2 fun ha => hx (adjoin_membership_in_base_field e ha))
  let τ : MvPolynomial s k →ₐ[k] MvPolynomial s k := MvPolynomial.aeval fun i => -MvPolynomial.X i
  have inv : τ.comp τ = AlgHom.id _ _ := MvPolynomial.algHom_ext fun i => by simp [τ]
  obtain ⟨ψ, hψ⟩ :=
    polynomial_ring_aut_extension_to_complex hs (AlgEquiv.ofAlgHom τ τ inv inv).toRingEquiv
  have a : ψ x = -x := by simpa [τ] using! hψ (MvPolynomial.X ⟨x, hxs rfl⟩)
  rw [h ψ fun a => by simpa [τ] using! hψ (MvPolynomial.C a), self_eq_neg] at a
  exact hx ⟨0, by rw [a, map_zero]⟩

end

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open MvPolynomial Cardinal

theorem countable_charzero_field_embeds_into_complex (L : Type) [Field L] [Countable L] [CharZero L] :
    Nonempty (L →+* ℂ) := by
  let M := AlgebraicClosure (FractionRing (MvPolynomial ℂ L))
  have h1 : #(FractionRing (MvPolynomial ℂ L)) = 𝔠 := by
    rw [FractionRing.cardinalMk, MvPolynomial.cardinalMk_eq_max, mk_complex]
    simp [aleph0_le_continuum]
  have h2 : #M = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max _ _).trans
    (by rw [h1]; simp [aleph0_le_continuum])) (h1 ▸ mk_le_of_injective (algebraMap _ M).injective)
  have : CharZero M := algebraRat.charZero _
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := M) (L := ℂ)
    (h2 ▸ aleph0_lt_continuum) (Cardinal.eq.1 (h2.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp (algebraMap L M)⟩

theorem algebraic_extension_of_countable_field_is_countable (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L]
    [Countable F] : Countable L :=
  mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max F _).trans (by simp))

theorem factorization_through_alg_closed_field {F Ω : Type} [Field F] [Countable F] [Field Ω]
    [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  let _ := e.toAlgebra
  have : CharZero F := i.charZero
  let K := IntermediateField.adjoin F X
  have := hX.to_subtype
  have : Countable K := mk_le_aleph0_iff.1
    ((IntermediateField.cardinalMk_adjoin_le F _).trans (by simp))
  have := algebraicClosure.isAlgClosure K Ω
  have h1 := this.isAlgClosed
  have := algebraicClosure.isAlgebraic K Ω
  have := algebraic_extension_of_countable_field_is_countable K (algebraicClosure K Ω)
  let e' : F →+* algebraicClosure K Ω := (algebraMap K _).comp (algebraMap F K)
  have : CharZero (algebraicClosure K Ω) := (RingHom.charZero_iff e'.injective).1 inferInstance
  obtain ⟨g⟩ := countable_charzero_field_embeds_into_complex (algebraicClosure K Ω)
  obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding (g.comp e') i
  exact ⟨algebraicClosure K Ω, inferInstance, h1, e', algebraMap _ Ω, σ.toRingHom.comp g, rfl,
    RingHom.ext hσ, fun z hz => ⟨algebraMap K _ ⟨z, IntermediateField.subset_adjoin _ _ hz⟩, rfl⟩⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem factorization_through_alg_closed_field_v2 {F Ω : Type} [Field F] [Countable F] [Field Ω]
    [IsAlgClosed Ω]
    (i : F →+* ℂ) (e : F →+* Ω) {X : Set Ω} (hX : X.Countable) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (e' : F →+* L) (f : L →+* Ω) (g : L →+* ℂ),
      f.comp e' = e ∧ g.comp e' = i ∧ X ⊆ f.range := by
  exact factorization_through_alg_closed_field i e hX

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
