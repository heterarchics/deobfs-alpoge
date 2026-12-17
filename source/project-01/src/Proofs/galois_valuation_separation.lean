import Proofs.valuation_automorphism_invariance

namespace bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem galois_conjugates_valuation_separation [DecidableEq E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    ((minpoly K γ).aroots E).toFinset.card = (minpoly K γ).natDegree ∧
      (∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∃ σ : E ≃ₐ[K] E, σ γ = r) ∧
      (∀ r ∈ ((minpoly K γ).aroots E).toFinset, O.valuation r = O.valuation γ) ∧
      ∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∀ r' ∈ ((minpoly K γ).aroots E).toFinset, r ≠ r' →
        O.valuation (r - r') = O.valuation γ := by
  have halg : IsAlgebraic K γ := (Algebra.IsIntegral.isIntegral γ).isAlgebraic
  have hsplit : Polynomial.Splits ((minpoly K γ).map (algebraMap K E)) :=
    Normal.splits inferInstance γ
  have h_minpoly_separable : ((minpoly K γ).map (algebraMap K E)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K γ)
  have hconj : ∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∃ σ : E ≃ₐ[K] E, σ γ = r := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hr
    exact minpoly.exists_algEquiv_of_root' halg hr.2
  refine ⟨?_, hconj, fun r hr => ?_, fun r hr r' hr' kernel_nonzero => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots h_minpoly_separable),
      Polynomial.splits_iff_card_roots.mp hsplit, Polynomial.natDegree_map]
  · obtain ⟨σ, rfl⟩ := hconj r hr
    exact valuation_invariant_under_automorphism_galois_valuation_kahler O σ (hσ σ) γ
  · obtain ⟨σ, rfl⟩ := hconj r hr
    obtain ⟨τ, rfl⟩ := hconj r' hr'
    have h : σ γ - τ γ = τ (τ.symm (σ γ) - γ) := by rw [map_sub, AlgEquiv.apply_symm_apply]
    rw [h, valuation_invariant_under_automorphism_galois_valuation_kahler O τ (hσ τ)]
    rcases hsep (σ.trans τ.symm) with h' | h'
    · rw [AlgEquiv.trans_apply] at h'
      exact absurd (τ.symm.injective (h'.trans (τ.symm_apply_apply γ).symm)) kernel_nonzero
    · rwa [AlgEquiv.trans_apply] at h'

end bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler
