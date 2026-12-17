module
public import Proofs.height_bound_auxiliary
public import Proofs.derivation_transcendence_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem transcendence_basis_exists_for_pair (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    ∃ S : Fin P.n → ι, IsTranscendenceBasis ℚ (y ∘ S) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) P.K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Finite t := ((Set.finite_range y).subset height_one_spectrum_of_maximal).to_subtype
  let e := (Finite.equivFin t).symm
  have hT : IsTranscendenceBasis ℚ (((↑) : t → P.K) ∘ e) := ht.comp_equiv e
  obtain ⟨b⟩ := bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis.transcendence_basis_gives_derivation_basis_derivations_transcendence_basis hT
  have hc : Nat.card t = P.n := by
    have := Module.Finite.of_basis P.shift_deriv
    have h := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis P.shift_deriv)
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  choose S hS using fun j : Fin (Nat.card t) => height_one_spectrum_of_maximal (e j).2
  refine ⟨S ∘ finCongr hc.symm, ?_⟩
  have hyS : y ∘ (S ∘ finCongr hc.symm) = (((↑) : t → P.K) ∘ e) ∘ finCongr hc.symm := by
    funext j
    exact hS _
  rw [hyS]
  exact hT.comp_equiv _

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
