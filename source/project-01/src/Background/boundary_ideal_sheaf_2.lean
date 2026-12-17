import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.comap_subscheme_isomorphism
import Background.ideal_sheaf_resolution_2
import Background.diagram_sequence_construction
import Background.boundary_resolution
import Background.divisor_cover_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem ideal_sheaf_data_ker_le {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev boundary_connected_component_set (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set T.ideal T.mult}

abbrev boundary_open_subscheme_opens (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundary_connected_component_set T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨boundary_connected_component_set T j hj, h⟩

theorem mult_is_at_least_one (T : torsion_data.{u}) (hV : T.good_hypotheses) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem boundary_comap_condition_ideal_sheaf_boundary_tower_3 (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.ultrafilter_limit_homomorphism) :
    ideal_sheaf_smooth_over_field (s.composed_projection 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : ideal_sheaf_smooth_over_field T.stratum_inclusion (T.boundary.get ⟨j, hj⟩) :=
    ((tale_covering_condition_iff T.stratum_inclusion T.boundary).1 hV.tale_covering_3).1 _ hmem
  rw [tower_with_ideal_data.strat_morphism_zero_eq_iso_zero_comp_p]
  exact comap_subscheme_iso.ideal_sheaf_data_invariant_under_iso T.stratum_inclusion s.toblowup_sequence.isoZero _ hD

theorem eq_ker_when_open (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (boundary_connected_component_set T j hj)) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((boundary_open_subscheme_opens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  boundary_j_kernel_of_open_connected T j hj h

theorem eq_top_when_not_open (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundary_connected_component_set T j hj)) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ :=
  boundary_j_top_when_not_open T j hj h

theorem support_subset_boundary_support (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (boundary_connected_component_set T j hj)
  · rw [eq_ker_when_open T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (ideal_sheaf_data_ker_le (T.boundary.get ⟨j, hj⟩) (boundary_open_subscheme_opens T j hj h).ι))
  · rw [eq_top_when_not_open T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def boundary_kernel_preimage_is_open (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (boundary_connected_component_set T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((boundary_open_subscheme_opens T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      boundary_connected_component_set T j hj

theorem kernel_support_preimage_is_open (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : boundary_kernel_preimage_is_open T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (boundary_connected_component_set T j hj)
  · rw [eq_ker_when_open T j hj h, hc h]
    exact h
  · rw [eq_top_when_not_open T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
