import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.closed_immersion_pullback
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_data_comap_eq_kernel {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    pushforward_ideal f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem closed_immersion_comap_support_image {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(pushforward_ideal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [ideal_sheaf_data_comap_eq_kernel, hsup, hcomp, hclosed.closure_eq]

private theorem closed_immersion_factors_through_kernel_ideal_sheaf_smooth_resolution {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem smooth_postcompose_iso {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem smooth_descends_through_closed_immersion_comap {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((pushforward_ideal ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := closed_immersion_factors_through_kernel_ideal_sheaf_smooth_resolution (Z.subschemeι ≫ ι)
  rw [ideal_sheaf_data_comap_eq_kernel ι Z]
  refine smooth_postcompose_iso e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace scheme_tower

theorem tower_shift_proj_zero {X : Scheme.{u}} (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (CategoryStruct.id X) Z) (d : scheme_tower X) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj 0 = CategoryStruct.id X := by
  rw [scheme_tower.proj_zero_2, scheme_tower.dia_extend_iso_zero, CategoryTheory.Iso.refl_hom]

theorem tower_shift_proj_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (CategoryStruct.id X) Z) (d : scheme_tower X) (t : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj (0 + 1)
        = (scheme_tower.dia_extend Z morphism_evaluation_at_points d).map 0 ≫ (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj 0 :=
      scheme_tower.proj_succ (scheme_tower.dia_extend Z morphism_evaluation_at_points d) 0
    have e2 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj 0 = (scheme_tower.dia_extend Z morphism_evaluation_at_points d).isoZero.hom :=
      scheme_tower.proj_zero_2 (scheme_tower.dia_extend Z morphism_evaluation_at_points d)
    have eval_rename_sum_inr_eq_aeval_map : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).isoZero = Iso.refl X :=
      scheme_tower.dia_extend_iso_zero Z morphism_evaluation_at_points d
    have bounded_rational_projection_with_lifting_main_implication_chains : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).map 0 = d.isoZero.hom :=
      scheme_tower.dia_extend_map_zero Z morphism_evaluation_at_points d
    have main_implication_chain_main_implication_chains_2 : d.proj 0 = d.isoZero.hom := scheme_tower.proj_zero_2 d
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj (n + 1 + 1)
        = (scheme_tower.dia_extend Z morphism_evaluation_at_points d).map (n + 1) ≫ (scheme_tower.dia_extend Z morphism_evaluation_at_points d).proj (n + 1) :=
      scheme_tower.proj_succ (scheme_tower.dia_extend Z morphism_evaluation_at_points d) (n + 1)
    have e2 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).map (n + 1) = d.map n :=
      scheme_tower.dia_extend_map_succ Z morphism_evaluation_at_points d n
    rw [e1, e2, ih]
    exact (scheme_tower.proj_succ d n).symm

theorem tower_shift_comap_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (CategoryStruct.id X) Z) (d : scheme_tower X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (t + 1) = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.iterated_ideal_base_case I₁ m).symm
  | succ n ih =>
    rewrite [scheme_tower.iterated_ideal_succ_case (scheme_tower.dia_extend Z morphism_evaluation_at_points d) I m (n + 1),
      scheme_tower.iterated_ideal_succ_case d I₁ m n, ih,
      scheme_tower.dia_extend_map_succ Z morphism_evaluation_at_points d n, scheme_tower.center_succ_eq_d_center Z morphism_evaluation_at_points d n]
    rfl

theorem tower_shift_list_comap_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (morphism_evaluation_at_points : normalized_blowup (CategoryStruct.id X) Z) (d : scheme_tower X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (scheme_tower.dia_extend Z morphism_evaluation_at_points d).iterated_boundary_list E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).iterated_boundary_list E (t + 1) = d.iterated_boundary_list E₁ t := by
  induction t with
  | zero =>
      rw [scheme_tower.iterated_boundary_list_zero]
      exact h1
  | succ n ih =>
      rw [scheme_tower.iterated_boundary_list_succ (scheme_tower.dia_extend Z morphism_evaluation_at_points d) E (n + 1),
        scheme_tower.iterated_boundary_list_succ d E₁ n, ih, scheme_tower.dia_extend_map_succ Z morphism_evaluation_at_points d n,
        scheme_tower.center_succ_eq_d_center Z morphism_evaluation_at_points d n]
      all_goals rfl

end scheme_tower

namespace ideal_sheaf_boundary_tower

theorem smoothness_of_tower_centers (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).tower_data_type)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion)) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence := s.boundary_chart_smooth_morphism t ht
  have h_next_component := proj_compatibility_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t
  have h2 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion)
      = s.stratum_inclusion t ≫ (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ ≫ T.stratum_inclusion) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj t ⟶ T.scheme) => g ≫ T.stratum_inclusion)
          h_next_component).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion))) :=
    Eq.mpr
      (congrArg
        (fun g : ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      aeval_homogeneous_scaling_span_integrality_transcendence
  exact Eq.mpr
    (congrArg
      (fun Z : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion)))
      (boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t))
    (smooth_descends_through_closed_immersion_comap (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion) key)

theorem support_image_under_construction (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).tower_data_type)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) :
    (↑((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).center t).support :
          Set ↥((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj t)) := by
  have h1 : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t =
      pushforward_ideal (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t
  have h2 : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).center t = s.center t :=
    deformation_data_ideal_sheaf_smooth_resolution.center_preserved s t
  rw [h1, h2]
  exact closed_immersion_comap_support_image
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
