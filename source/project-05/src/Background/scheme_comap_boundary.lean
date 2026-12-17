import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.subscheme_pullback_morphism
import Background.diagram_sequence_construction
import Background.fiber_product_scheme_iso
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_validity
import Background.ideal_sheaf_pullback_6
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem isomorphism_is_smooth {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem isomorphism_is_surjective {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comap_congr_morphism {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem comap_list_map_composition_ideal_sheaf_boundary_tower_3 {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem comap_list_map_eq_of_eq {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem beq_respects_list_eq_right {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top A B) (hB : B = B') : torsion_data.equivalent_non_top A B' :=
  hB ▸ h

private theorem boundary_comap_pullback_square (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (morphism_evaluation_at_points : Z = (T.boundary.get ⟨j, hj⟩).comap (pullback_fst_specialization_map T K f)) :
    IsPullback (comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩) Z morphism_evaluation_at_points)
      (Z.subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
      (spec_map_of_field_hom T.base K f) := by
  have h2 : IsPullback (pullback_fst_specialization_map T K f) ((T.base_change_along_field_ext K f).stratum_inclusion) T.stratum_inclusion
      (spec_map_of_field_hom T.base K f) := IsPullback.of_hasPullback _ _
  exact (subscheme_comap_is_pullback _ _ (pullback_fst_specialization_map T K f)
    (T.boundary.get ⟨j, hj⟩) Z morphism_evaluation_at_points).paste_vert h2

theorem boundary_modification_smooth_surjective (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData) (h_j_le_e : j < E'.length)
    (exists_index_x : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap (pullback_fst_specialization_map T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (w_target : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (ideal_comap_eq_4 : I₀' = I₀.comap (pullback_fst_specialization_map T K f))
    (det_w_nonzero : torsion_data.equivalent_non_top (List.take (E'.length - 1) (w_target.eraseIdx j))
      (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, h_j_le_e⟩).subscheme ⟶ ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      torsion_data.equivalent_non_top E'' ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
            (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) =
          boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
            (E'.get ⟨j, h_j_le_e⟩) exists_index_x ∧
      e ≫ (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').stratum_inclusion =
          (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion ∧
      torsion_data.equivalent_non_top
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.base_change_along_field_ext K f).subst (E'.get ⟨j, h_j_le_e⟩).subscheme
            ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
            (I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
              (List.take (E'.length - 1) (w_target.eraseIdx j)))).good_hypotheses →
          (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').good_hypotheses) ∧
      (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').dim =
        ((T.base_change_along_field_ext K f).subst (E'.get ⟨j, h_j_le_e⟩).subscheme
            ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
            (I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
              (List.take (E'.length - 1) (w_target.eraseIdx j)))).dim := by
  classical
  subst ideal_comap_eq_4
  have hsq : IsPullback
      (comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) exists_index_x)
      ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
      (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
      (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) :=
    boundary_comap_pullback_square T j hj K f (E'.get ⟨j, h_j_le_e⟩) exists_index_x
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
        (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
        (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f))
      (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
      (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨partial_diag_product, hfst, hsnd, h_diag_product, h_inv_sq_le_b_sq⟩ :
      ∃ partial_diag_product : _ ≅ _,
        partial_diag_product.hom ≫ CategoryTheory.Limits.pullback.fst (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
              (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) =
            comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_j_le_e⟩) exists_index_x ∧
          partial_diag_product.hom ≫ CategoryTheory.Limits.pullback.snd (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
              (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion ∧
          partial_diag_product.inv ≫ comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_j_le_e⟩) exists_index_x =
            CategoryTheory.Limits.pullback.fst (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
              (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) ∧
          partial_diag_product.inv ≫ ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) =
            CategoryTheory.Limits.pullback.snd (substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
              (spec_map_of_field_hom (substitute_boundary_subscheme T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have h_boundary_ideal : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
        (E'.get ⟨j, h_j_le_e⟩) exists_index_x
      = comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, h_j_le_e⟩) exists_index_x := rfl
  have hbe := comap_preserves_relation (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_j_le_e⟩) exists_index_x (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (w_target.eraseIdx j)) det_w_nonzero
  refine ⟨List.map (fun D : (E'.get ⟨j, h_j_le_e⟩).subscheme.IdealSheafData => D.comap partial_diag_product.inv)
      (List.map (fun D : (T.base_change_along_field_ext K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι) (List.take (E'.length - 1) (w_target.eraseIdx j))),
      partial_diag_product.hom, ?_, ?_, ?_, hfst.trans h_boundary_ideal.symm, hsnd, ?_, ?_,
      invariant_under_iso_ideal_sheaf_smooth_resolution partial_diag_product.symm⟩
  · exact isomorphism_is_smooth partial_diag_product.hom
  · exact isomorphism_is_surjective partial_diag_product.hom
  · exact beq_respects_list_eq_right (torsion_data.equivalent_non_top.reindex_T partial_diag_product.inv hbe)
      (((comap_list_map_composition_ideal_sheaf_boundary_tower_3 partial_diag_product.inv (comap_subscheme_morphism (pullback_fst_specialization_map T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) exists_index_x) _).trans
          (comap_list_map_eq_of_eq h_diag_product _)).trans
        (torsion_data.base_change_boundary_eq (substitute_boundary_subscheme T j hj I₀ E₀) K f).symm)
  · exact beq_respects_list_eq_right (torsion_data.equivalent_non_top.Le_refl _)
      (((comap_list_map_composition_ideal_sheaf_boundary_tower_3 partial_diag_product.hom partial_diag_product.inv _).trans
          (comap_list_map_eq_of_eq partial_diag_product.hom_inv_id _)).trans (comap_identity_eq_self _ _)).symm
  · intro hS
    have complex_sign_to_zmod2 := property_preserved_under_iso_ideal_sheaf_smooth_resolution_2 partial_diag_product.symm
      ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
      ((I₀.comap (pullback_fst_specialization_map T K f)).comap (E'.get ⟨j, h_j_le_e⟩).subschemeι) T.mult
      (List.map (fun D : (T.base_change_along_field_ext K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι) (List.take (E'.length - 1) (w_target.eraseIdx j))) hS
    have hp : partial_diag_product.symm.hom ≫ ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
        = ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).stratum_inclusion := h_inv_sq_le_b_sq
    have s1 : (I₀.comap (pullback_fst_specialization_map T K f)).comap (E'.get ⟨j, h_j_le_e⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (comap_subscheme_morphism (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_j_le_e⟩) exists_index_x) :=
      (comap_subscheme_morphism_comap_compat (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_j_le_e⟩) exists_index_x I₀).symm
    have hI : ((I₀.comap (pullback_fst_specialization_map T K f)).comap
          (E'.get ⟨j, h_j_le_e⟩).subschemeι).comap partial_diag_product.symm.hom
        = ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, h_j_le_e⟩).subscheme.IdealSheafData => J.comap partial_diag_product.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ partial_diag_product.symm.hom _).symm.trans
            (comap_congr_morphism h_diag_product _)).trans
          (torsion_data.base_change_ideal_eq (substitute_boundary_subscheme T j hj I₀ E₀) K f).symm)
    exact mk_respects_equality hp hI rfl rfl complex_sign_to_zmod2

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
