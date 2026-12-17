import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem exists_finite_dimensional_transcendence_basis : exists_finite_dimensional := by
  intro L K _ _ _ ⟨Y⟩
  have hadj : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range Y.x)) K :=
    ⟨fun y => by
      have hy : y ∈ IntermediateField.adjoin L (Set.range Y.x) := by
        rw [Y.adjoin_eq_top_4]; trivial
      exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin L (Set.range Y.x))⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hadj
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range Y.x)
  have hfin : t.Finite := (Set.finite_range _).subset height_one_spectrum_of_maximal
  haveI := hfin.fintype
  exact ⟨Fintype.card t, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

end bounded_height_framework.height_valuation_transfer
