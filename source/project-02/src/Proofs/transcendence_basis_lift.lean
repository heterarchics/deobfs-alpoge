import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.transcendence_basis_galois_fixed

open MvPolynomial

section Extend

variable {R Ω ι : Type*} [Field R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

theorem transcendence_basis_ring_equiv_lifts {v : ι → Ω} (frame_derivative_formula : IsTranscendenceBasis R v)
    (φ : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ σ : Ω ≃+* Ω, ∀ p, σ (aeval v p) = aeval v (φ p) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v frame_derivative_formula
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R (Set.range v) :=
    frame_derivative_formula.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans frame_derivative_formula.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun p => ?_⟩
  rw [← frame_derivative_formula.1.algebraMap_aevalEquiv, ← frame_derivative_formula.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e]

end Extend

theorem fixed_by_all_automorphisms_implies_base {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] [CharZero E]
    [IsAlgClosed Ω] (x : Ω) (hx : ∀ σ : Ω ≃ₐ[E] Ω, σ x = x) :
    x ∈ Set.range (algebraMap E Ω) := by
  classical
  let A := algebraicClosure E Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  by_cases halg : IsAlgebraic E x
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis A Ω
    have hxA : x ∈ A := mem_algebraicClosure_iff.mpr halg
    have key : (⟨x, hxA⟩ : A) ∈ Set.range (algebraMap E A) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      obtain ⟨σ, hσ⟩ :=
        transcendence_basis_ring_equiv_lifts hB (MvPolynomial.mapEquiv _ τ.toRingEquiv)
      have h_sigma_7 : ∀ a : A, σ (a : Ω) = ((τ a : A) : Ω) := by
        intro a
        simpa using hσ (C a)
      let shift_property : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
        simpa using h_sigma_7 (algebraMap E A c))
      apply Subtype.ext
      rw [← h_sigma_7]
      exact hx shift_property
    obtain ⟨c, hc⟩ := key
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  · exfalso
    have hxA : Transcendental A x := fun h => halg (h.restrictScalars E)
    have hind : AlgebraicIndepOn A id ({x} : Set Ω) :=
      algebraicIndependent_unique_type_iff.mpr hxA
    obtain ⟨T, h_prod_ne_zero, hT⟩ := exists_isTranscendenceBasis_superset hind
    let i0 : T := ⟨x, h_prod_ne_zero rfl⟩
    let f : T → MvPolynomial T A := fun i => if i = i0 then X i + 1 else X i
    let g : T → MvPolynomial T A := fun i => if i = i0 then X i - 1 else X i
    let φ : MvPolynomial T A ≃ₐ[A] MvPolynomial T A :=
      AlgEquiv.ofAlgHom (aeval f) (aeval g)
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
    obtain ⟨σ, hσ⟩ := transcendence_basis_ring_equiv_lifts hT φ.toRingEquiv
    have h_sigma_7 : ∀ a : A, σ (a : Ω) = a := by
      intro a
      have h := hσ (algebraMap A (MvPolynomial T A) a)
      rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
      simpa using h
    let shift_property : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
      simpa using h_sigma_7 (algebraMap E A c))
    have h1 : σ x = x + 1 := by
      simpa [φ, f, i0] using hσ (X i0)
    have h2 := hx shift_property
    change σ x = x at h2
    rw [h1] at h2
    simp at h2

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.transcendence_basis_galois_fixed
