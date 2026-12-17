import Proofs.valuation_wronskian_implications

namespace bounded_height_framework_2.schneider_transcendence_height.derivation_transcendence_basis_extension

theorem transcendence_basis_preserved_under_ring_hom {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end bounded_height_framework_2.schneider_transcendence_height.derivation_transcendence_basis_extension
