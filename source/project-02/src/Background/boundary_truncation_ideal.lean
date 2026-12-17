import Mathlib
import Background.blowup_factorization
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.inductive_tower_preservation
import Background.smooth_pullback_ideal
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.blowup_noetherian_preservation
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem boundary_extend_preserves_property
    (h_good_hypotheses_10 : ∀ (S : torsion_data.{u}) (F : List S.scheme.IdealSheafData), S.good_hypotheses →
      torsion_data.equivalent_non_top S.boundary F → (S.set_boundary F).good_hypotheses)
    (T : torsion_data.{u}) (E' : List T.scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top T.boundary E')
    (hV : (T.set_boundary E').good_hypotheses) : T.good_hypotheses := by
  have h_equiv_non_top_4 : torsion_data.equivalent_non_top (T.set_boundary E').boundary T.boundary := h_sup_le_sup.symm
  have h := h_good_hypotheses_10 (T.set_boundary E') T.boundary hV h_equiv_non_top_4
  have he : (T.set_boundary E').set_boundary T.boundary = T := torsion_data.extend_roundtrip_id T
  rwa [he] at h

private theorem boundary_element_agreement_after_truncation (S : torsion_data.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (h_j_le_e : j < E'.length)
    (hj : j < S.boundary.length)
    (exists_index_x : E'.get ⟨j, h_j_le_e⟩ = S.boundary.get ⟨j, hj⟩) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (S.set_boundary E') j h_j_le_e = ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 S j hj := by
  rw [ideal_sheaf_boundary_tower.boundary_step_equals_boundary_ideal (S.set_boundary E') j h_j_le_e,
    ideal_sheaf_boundary_tower.boundary_step_equals_boundary_ideal S j hj]
  exact congrArg (fun D => ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 S.ideal S.mult D) exists_index_x

private theorem coercion_ideal_sheaf_data_eq_ideal (S : torsion_data.{u}) :
    ideal_sheaf_boundary_tower.ideal_comap_identity S = S.ideal := by
  unfold ideal_sheaf_boundary_tower.ideal_comap_identity
  simp [Scheme.IdealSheafData.comap_id]

theorem boundary_compatibility_with_base_change
    {hres : existence_of_factorization_through_closed_immersion.{u}} {hno : noetherian_preservation_prop.{u}}
    (second_deriv_bound_2 : resolution_inductive_conditions hres hno)
    (h_good_hypotheses_10 : ∀ (S : torsion_data.{u}) (F : List S.scheme.IdealSheafData), S.good_hypotheses →
      torsion_data.equivalent_non_top S.boundary F → (S.set_boundary F).good_hypotheses) :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
        torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary →
          ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses →
            ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
              (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f) := by
  intro T hV K iK h_intro_bound_5 f E' h_sup_le_sup j hj h_j_le_e h_intro_134 hV'
  have h_decomp_component : (T.base_change_along_field_ext K f).good_hypotheses :=
    boundary_extend_preserves_property h_good_hypotheses_10 (T.base_change_along_field_ext K f) E' h_sup_le_sup hV'
  have hj' : j < (T.base_change_along_field_ext K f).boundary.length := by
    have h := congrArg List.length h_intro_134
    rw [List.length_take, List.length_take] at h
    omega
  have exists_index_x : E'.get ⟨j, h_j_le_e⟩ = (T.base_change_along_field_ext K f).boundary.get ⟨j, hj'⟩ :=
    list_take_succ_eq_get_eq_public E' (T.base_change_along_field_ext K f).boundary j h_intro_134 h_j_le_e hj'
  rw [boundary_element_agreement_after_truncation (T.base_change_along_field_ext K f) E' j h_j_le_e hj' exists_index_x]
  exact second_deriv_bound_2.good_hypotheses_11 T hV K f h_decomp_component j hj hj'

theorem ideal_commutation_with_base_change :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
      ideal_sheaf_boundary_tower.ideal_comap_identity ((T.base_change_along_field_ext K f).set_boundary E') =
        (ideal_sheaf_boundary_tower.ideal_comap_identity T).comap (pullback_fst_specialization_map T K f) := by
  intro T K iK h_intro_bound_5 f E'
  rw [coercion_ideal_sheaf_data_eq_ideal, coercion_ideal_sheaf_data_eq_ideal, torsion_data.extend_ideal_eq]
  exact torsion_data.base_change_ideal_eq T K f

end ideal_sheaf_smooth_resolution
