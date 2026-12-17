import Proofs.equivariant_height_growth

namespace matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {Y : shimura_data_matrix_quadratic_forms g' k' Γ}
  {W : shimura_data_matrix_quadratic_forms g'' k'' Γ}

theorem membership_in_orbit_characterization {x : V (Fin g)} : x ∈ X.lattice_from_period_matrix_abelian_variety_classification ↔ ∃ a ∈ X.lattice, replace_form a = x := Iff.rfl

theorem Hom.hom_preserves_voronoi (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.lattice_from_period_matrix_abelian_variety_classification) : φ.real x ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  obtain ⟨a, ha, rfl⟩ := membership_in_orbit_characterization.1 h
  exact ⟨_, φ.lattice a ha, (φ.real_replace_form_eq a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  bounded_degree_polynomial_representation_height_integrality_etal := χ.bounded_degree_polynomial_representation_height_integrality_etal ∘ₗ φ.bounded_degree_polynomial_representation_height_integrality_etal
  real := χ.real ∘ₗ φ.real
  real_replace_form_eq a := by simp [φ.real_replace_form_eq, χ.real_replace_form_eq]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.isometry_reflects_lattice.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.isometry_reflects_lattice) (h' : φ.isometry_reflects_lattice) :
    (χ.comp φ).isometry_reflects_lattice :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.identity_is_polynomial_growth : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.hom_id_property : (Hom.identity_is_polynomial_growth X).isometry_reflects_lattice := ⟨fun _ _ => rfl, fun _ h => h⟩

end matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms
