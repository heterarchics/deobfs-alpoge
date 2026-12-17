module

public import Proofs.torsion_descent_height

public section

namespace valuation_height_bounds_4

open WeierstrassCurve

theorem main_theorem_valuation_height_bounds_5_3 : galois_stable_torsion_descends := by
  intro F _ _ W L T hT
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hfix : ∀ σ ∈ L.fixingSubgroup, σ x = x ∧ σ y = y := fun σ hσ ↦ by
    simpa [galois_action_on_weierstrass_points, Affine.Point.map_some] using hT σ hσ
  have hmem : ∀ z, (∀ σ ∈ L.fixingSubgroup, σ z = z) → z ∈ L := fun z hz ↦ by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ ↦ hz σ σ.2
  have hx := hmem x fun σ hσ ↦ (hfix σ hσ).1
  have hy := hmem y fun σ hσ ↦ (hfix σ hσ).2
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

end valuation_height_bounds_4
