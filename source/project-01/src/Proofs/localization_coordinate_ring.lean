module
public import Proofs.minor_divisibility_lifting

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework_2.graded_localization_algebra

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem localization_away_subalgebra_instance {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (adjoin_inverse_eval K h)] (hle : A ≤ adjoin_inverse_eval K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (adjoin_inverse_eval K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ r : R, algebraMap A (adjoin_inverse_eval K h) (algebraMap R A r) = algebraMap R (adjoin_inverse_eval K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem hypotheses_implies_coordinate_property_valuation_ring_division_transfer_3 : hypotheses_implies_coordinate_property_valuation_ring_division_transfer_2 := by
  intro hloc h_closed_bound R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : adjoin_inverse_eval K (F.den i) ≤ adjoin_inverse_eval K h := hmono _ hd
  let : Algebra (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (adjoin_inverse_eval K (F.den i)) L :=
    ((algebraMap (adjoin_inverse_eval K h) L).comp (algebraMap (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h))).toAlgebra
  have : IsScalarTower (adjoin_inverse_eval K (F.den i)) (adjoin_inverse_eval K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := localization_away_subalgebra_instance hle
  exact (h_closed_bound _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
