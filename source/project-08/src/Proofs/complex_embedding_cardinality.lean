module
public import Proofs.analytic_torsion_convergence
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace valuation_height_bounds_4

open Cardinal

private abbrev mv_poly_frac_ring (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev mv_poly_alg_closure (K : Type) [Field K] : Type :=
  AlgebraicClosure (mv_poly_frac_ring K)

private theorem alg_closure_cardinality_eq_complex (K : Type) [Field K] [Countable K] :
    #(mv_poly_alg_closure K) = #ℂ := by
  apply le_antisymm
  · calc #(mv_poly_alg_closure K)
        ≤ max #(mv_poly_frac_ring K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → mv_poly_alg_closure K := fun z ↦
      algebraMap (mv_poly_frac_ring K) (mv_poly_alg_closure K)
        (algebraMap (MvPolynomial ℂ K) (mv_poly_frac_ring K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (mv_poly_frac_ring K) (mv_poly_alg_closure K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (mv_poly_frac_ring K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem embeddable_into_complex_numbers_main : embeddable_into_complex_numbers := by
  intro K _ _ _
  have hM : ℵ₀ < #(mv_poly_alg_closure K) := by
    rw [alg_closure_cardinality_eq_complex, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (alg_closure_cardinality_eq_complex K))
  exact ⟨e.toRingHom.comp (algebraMap K (mv_poly_alg_closure K))⟩

end valuation_height_bounds_4
