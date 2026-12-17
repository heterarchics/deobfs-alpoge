import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_data_subscheme
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.boundary_divisor_smooth
import Background.diagram_sequence_construction
import Background.boundary_subscheme_smooth
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

theorem boundary_ideal_trivial_at_multiplicity_one
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (ideal_restriction_norm_bound : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).good_hypotheses)
    (h_push_eq_2 : T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ := by
  by_cases h : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)
  · have hnz : gen_generic_preservation J := ideal_restriction_norm_bound.generic_preservation_2
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [h_push_eq_2]
      exact ideal_sheaf_data_map_comap_eq _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (multiplicity_pos_iff_support T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := comap_ideal_sheaf_stalk_le (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (multiplicity_pos_iff_support J y).mp (le_trans h1 h2)
    have hempty : boundary_support_set_ideal_sheaf_smooth_resolution T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, h_c_bound_3, hxC, weight_bound_3⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have h_c_prime : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, h_c_prime⟩, h_c_bound_3⟩, fun u hu h_unit_cofactor => le_of_eq (weight_bound_3 u hu.2 h_unit_cofactor)⟩
      refine hnz C hC ?_
      intro y h_c_exists_2
      have hyc : y ∈ connectedComponent x :=
        h_c_bound_3.isPreconnected.subset_connectedComponent h_c_prime h_c_exists_2
      have h1 := hx hyc
      rw [hm] at h1
      have h_coeff_eq_13 : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ ideal_sheaf_vanishing_set T.ideal 1 := h1
      exact hsub y ((ideal_sheaf_vanishing_one_iff_support T.ideal _).mp h_coeff_eq_13)
    rw [boundary_component_eq_open_support T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty,
      support_of_ideal_data_open (T.boundary.get ⟨j, hj⟩) ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩
        (boundary_support_set_is_closed T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact boundary_component_eq_top_when_not_open T j hj h

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
