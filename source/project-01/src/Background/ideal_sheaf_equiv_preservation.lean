import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.ideal_sheaf_comap_id
import Background.diagram_sequence_construction
import Background.boundary_resolution
import Background.scheme_morphism_properties
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem filter_map_commutes_under_predicate {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem ideal_sheaf_equiv_preserved_under_map {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : torsion_data.equivalent_non_top A B) :
    torsion_data.equivalent_non_top (A.map g) (B.map g) := by
  rw [torsion_data.equivalent_non_top_iff] at h ⊢
  unfold torsion_data.filter_non_top at h ⊢
  refine filter_map_commutes_under_predicate _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem ideal_sheaf_equiv_after_comap_erase {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : torsion_data.equivalent_non_top (A.eraseIdx a) (B.eraseIdx b)) :
    torsion_data.equivalent_non_top
      (List.take (A.length - 1)
        ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [ideal_sheaf_data_comap (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [ideal_sheaf_data_comap (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => ideal_sheaf_data_ker_of_morphism (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show ideal_sheaf_data_ker_of_morphism (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := comap_ideal_le_ideal_sheaf_map (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [ideal_sheaf_data_comap (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => ideal_sheaf_data_ker_of_morphism (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        ideal_sheaf_data_ker_of_morphism (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact ideal_sheaf_equiv_preserved_under_map (fun D : X.IdealSheafData => ideal_sheaf_data_ker_of_morphism (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem ideal_sheaf_data_index_independence (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ hj₂ = restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ hj₁ := by
  unfold restricted_ideal_at_boundary_j
  rw [boundary_lookup_congruence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem ideal_sheaf_data_erase_consistency (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_sup_le_sup : torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    torsion_data.equivalent_non_top
      (List.take (L₂.length - 1) ((restricted_boundary_at_j (T.set_boundary L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((restricted_boundary_at_j (T.set_boundary L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold restricted_boundary_at_j
  rw [boundary_lookup_congruence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact ideal_sheaf_equiv_after_comap_erase
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ h_sup_le_sup

theorem inductive_hypothesis_bundle_is_theorem : inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u} :=
  ⟨identity_is_smooth, identity_is_surjective, ideal_sheaf_data_index_independence, ideal_sheaf_data_erase_consistency⟩

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
