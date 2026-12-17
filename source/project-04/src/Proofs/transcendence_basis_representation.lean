module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section
namespace bounded_height_framework.distance_completeness.transcendence_basis_derivation

theorem transcendence_basis_element_bounded_dependence {K ι : Type} [Field K] [CharZero K] {τ : ι → K} (hτ : IsTranscendenceBasis ℚ τ) (f : K) :
    ∃ g, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g τ f := by
  classical
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option ι => o.elim f τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hQ : AlgebraicIndependent ℚ (fun o : Option ι => o.elim f τ) := h.extendScalars ℚ
    have ht := (hτ.1.option_iff_transcendental f).1 hQ
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) K := hτ.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic f)
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨H, hH, h_alg_indep_apply⟩ := hnot
  refine ⟨H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs, H, h_alg_indep_apply, ⟨Nat.le_add_right _ _, ?_⟩, hH⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

end bounded_height_framework.distance_completeness.transcendence_basis_derivation
