import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.diagram_morphism_tower
import Background.tow_structure_preserved
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.ideal_sheaf_pullback_3
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.list_eq_respects_properties
import Background.ideal_sheaf_list_relation
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace tower_comap_pullback

variable (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
  (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
  (s' : deformation_data_ideal_sheaf_smooth_resolution (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary)
  (approximation_admissibility : covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
  (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
  (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion))

theorem flat_ideal_sheaf_comap_whole
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (H : S.scheme.IdealSheafData) :
    divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)
      = (divisor_cover_construction.final_ideal_sheaf_data s H).comap approximation_admissibility.top_stratum_inclusion := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q) = s'.image_indices s'.length (H.comap q) := by
    rw [divisor_cover_construction.final_ideal_sheaf_data_unfold, stratification_ideal_multiplicity.eval_eq_tower_map]
  have h2 : divisor_cover_construction.final_ideal_sheaf_data s H = s.image_indices s.length H := by
    rw [divisor_cover_construction.final_ideal_sheaf_data_unfold, stratification_ideal_multiplicity.eval_eq_tower_map]
  rw [h1, h2]
  exact (stratified_ideal_sheaf_list.iterated_comap_flat_commutes S q s s' approximation_admissibility h_nonzero_points_sum hV hV' H).symm

include approximation_admissibility in
theorem tower_comap_equality
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hspec : boundary_step_inductive_hypothesis P 0 (A 0) closed_ball_in_X)
    (H : S.scheme.IdealSheafData)
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).dim ≤ T.dim)
    (h_product_bound_2 : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).dim)
    (hVU : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).good_hypotheses)
    (extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim ≤ T.dim)
    (h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim)
    (hVU' : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).good_hypotheses)
    (hsep : stratification_ideal_multiplicity.boundary_separation_condition S s S.boundary.length)
    (h_separation_bound : stratification_ideal_multiplicity.boundary_separation_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) :
    stratification_lift q
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length 0).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) S s
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length 0).to_ideal_sheaf_data.toblowup_sequence := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h_smooth : AlgebraicGeometry.Smooth approximation_admissibility.top_stratum_inclusion := covering_data_ideal_sheaf_smooth_resolution.smooth_terminal_map approximation_admissibility
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) :=
    stratification_ideal_multiplicity.smooth_3 h_nonzero_points_sum S hV s s.length le_rfl
  have h_locally_finite_type_22 : divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)
      = (divisor_cover_construction.final_ideal_sheaf_data s H).comap approximation_admissibility.top_stratum_inclusion :=
    flat_ideal_sheaf_comap_whole S q s s' approximation_admissibility h_nonzero_points_sum hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap approximation_admissibility.top_stratum_inclusion)
      [divisor_cover_construction.final_ideal_sheaf_data s H] = [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)] :=
    congrArg (fun Z => [Z]) h_locally_finite_type_22.symm
  have h_annulus_bound : torsion_data.equivalent_non_top
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap approximation_admissibility.top_stratum_inclusion)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length (s'.boundary s'.length)) :=
    stratified_ideal_sheaf_list.perm_symm
      (stratified_ideal_sheaf_list.boundary_drop_relation S q s s' approximation_admissibility h_nonzero_points_sum hV hV')
  have e1 : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
        S.boundary.length).pullback_structure (s'.obj s'.length)
      (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
        S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion).boundary
      = List.map (fun D => D.comap approximation_admissibility.top_stratum_inclusion)
        (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length).boundary :=
    torsion_data.pullback_boundary _ _ _ _
  have e2 := atlas_tower_lift_construction.extend_scheme_boundary_eq S s locally_finite_type_9
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length
  have eval_rename_sum_inr_eq_aeval_map := atlas_tower_lift_construction.extend_scheme_boundary_eq (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
    [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)] (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length
  have hbe : torsion_data.equivalent_non_top
      ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length).pullback_structure (s'.obj s'.length)
        (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion).boundary
      (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary := by
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h_locally_finite_type_22]
    exact stratified_ideal_sheaf_list.ideal_sheaf_list_relation_cons h_annulus_bound
  have h_intro_86 : List.take (0 + 1)
        (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary
      = List.take (0 + 1)
        ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
            S.boundary.length).pullback_structure (s'.obj s'.length)
          (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
            S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion).boundary := by
    have t : [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        = [(divisor_cover_construction.final_ideal_sheaf_data s H).comap approximation_admissibility.top_stratum_inclusion] := congrArg (fun Z => [Z]) h_locally_finite_type_22
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    exact t
  have term_tdbvyo : 0 < (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have term_oypcle : 0 < (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary.length := by
    rw [eval_rename_sum_inr_eq_aeval_map]
    simp
  have h_preimage_compl := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s locally_finite_type_9
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length hVU
  have h_mul_le_10 := stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s locally_finite_type_9
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length hVU
  have h_blowup_property := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s'
    h_locally_finite_type_8 [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
    (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length hVU'
  have hpb := stratified_ideal_sheaf_list.comap_decomposition_stratified_ideal_sheaf_list S q s s' approximation_admissibility h_nonzero_points_sum hV hV' locally_finite_type_9 h_locally_finite_type_8 aeval_homogeneous_scaling_span_integrality_transcendence
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length
    (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length
  have h_sum_elim_comp : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap approximation_admissibility.top_stratum_inclusion)
          [divisor_cover_construction.final_ideal_sheaf_data s H])
        (List.drop (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length (s'.boundary s'.length))
      = (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length (s'.boundary s'.length)))
      hlist).trans eval_rename_sum_inr_eq_aeval_map.symm
  have h_placeholder_4 :
      ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length).pullback_structure (s'.obj s'.length)
        (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion).set_boundary
        (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary
      = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length :=
    ((congrArg (fun L =>
        ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
            S.boundary.length).pullback_structure (s'.obj s'.length)
          (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
            S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion).set_boundary L) h_sum_elim_comp).symm.trans hpb).trans
      (congrArg (fun E => atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 E
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) hlist)
  have h_torsion_data_2 : ∀ W : torsion_data.{u},
      W = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length → W.good_hypotheses := by
    intro W hW
    subst hW
    exact hVU'
  have h_trace_zero_3 : ∀ W : torsion_data.{u},
      W = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact h_extend_scheme_4
  have h_torsion_data : ∀ W : torsion_data.{u},
      W = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length → W.multiplicity_bound_torsion_data_pullback_tower := by
    intro W hW
    subst hW
    exact h_blowup_property
  have h_torsion_bound : ∀ W : torsion_data.{u},
      W = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact term_oypcle
  have h_forall_torsion : ∀ W : torsion_data.{u},
      W = atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.stratum_inclusion, W.finite_type_multiplicity_condition hft := by
    intro W hW hft
    subst hW
    exact stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s' h_locally_finite_type_8
      [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length hVU'
  have h_inductive := @boundary_step_inductive_hypothesis.inductive_step_bound P 0 (A 0) closed_ball_in_X hspec
    (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length)
    hVU h_product_bound_2 h_preimage_compl h_mul_le_10 term_tdbvyo (s'.obj s'.length)
    (approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
      S.boundary.length).stratum_inclusion) approximation_admissibility.top_stratum_inclusion (covering_data_ideal_sheaf_smooth_resolution.smooth_terminal_map approximation_admissibility) rfl
    (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary
    hbe h_intro_86 (h_torsion_data_2 _ h_placeholder_4) (h_trace_zero_3 _ h_placeholder_4) (h_torsion_data _ h_placeholder_4) (h_forall_torsion _ h_placeholder_4 _)
    (h_torsion_bound _ h_placeholder_4)
  have hp : approximation_admissibility.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).stratum_inclusion
      = (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).stratum_inclusion :=
    (congrArg (fun mm => approximation_admissibility.top_stratum_inclusion ≫ mm)
        (atlas_tower_lift_construction.extend_scheme_base_eq S s locally_finite_type_9
          [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length)).trans
      ((stratified_ideal_sheaf_list.comm_square_top_morphism S q s s' approximation_admissibility).trans
        (atlas_tower_lift_construction.extend_scheme_base_eq (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).symm)
  have hI : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
        S.boundary.length).ideal.comap approximation_admissibility.top_stratum_inclusion
      = (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap approximation_admissibility.top_stratum_inclusion)
        (stratification_lift_construction.blowup_ideal_eq_target S s locally_finite_type_9
          [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length)).trans
      ((stratified_ideal_sheaf_list.comap_smooth S q s s' approximation_admissibility h_nonzero_points_sum hV hV' locally_finite_type_9 h_locally_finite_type_8 aeval_homogeneous_scaling_span_integrality_transcendence).trans
        (stratification_lift_construction.blowup_ideal_eq_target (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).symm)
  have exponential_inverse_for_level_two : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
        S.boundary.length).mult
      = (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).mult :=
    (atlas_tower_lift_construction.extend_scheme_mult_eq S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).trans
      (atlas_tower_lift_construction.extend_scheme_mult_eq (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).symm
  have inner : stratification_lift approximation_admissibility.top_stratum_inclusion
      (A 0 (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
          [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length)).toblowup_sequence
      (A 0 (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [divisor_cover_construction.final_ideal_sheaf_data s H]
          S.boundary.length)).toblowup_sequence :=
    tow_morphism_respects_eq (A 0) _ _ _ _ approximation_admissibility.top_stratum_inclusion _ _ _ _ _ _ _ _ hp hI exponential_inverse_for_level_two rfl h_inductive
  have ideal_sheaf_pos : 0 < ([divisor_cover_construction.final_ideal_sheaf_data s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have list_pos : 0 < ([divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)] ++
      (s'.boundary s'.length).drop (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).length := by simp
  obtain ⟨main_conjunction_third_group_holds, heq, -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A closed_ball_in_X 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length locally_finite_type_9 extend_scheme_def_eq h_product_bound_2 hVU ideal_sheaf_pos
    (boundary_resolution_invariance.boundary_take_n_disjoint_support S s S.boundary.length hsep)
  obtain ⟨h_step_result_2, heq', -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A closed_ball_in_X 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s'
    [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)] (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length
    h_locally_finite_type_8 extend_scheme h_extend_scheme_4 hVU' list_pos
    (boundary_resolution_invariance.boundary_take_n_disjoint_support (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length h_separation_bound)
  rw [heq, heq']
  exact lift_preserves_relation_diff_field q s _ s' _ hinv approximation_admissibility
    (inner.lift_implies_morphism_exists.some.tomatrix_step_function_data_structure)

include approximation_admissibility in
def tower_comap_exists
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hspec : boundary_step_inductive_hypothesis P 0 (A 0) closed_ball_in_X)
    (H : S.scheme.IdealSheafData)
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).dim ≤ T.dim)
    (h_product_bound_2 : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).dim)
    (hVU : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length).good_hypotheses)
    (extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim ≤ T.dim)
    (h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim)
    (hVU' : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).good_hypotheses)
    (hsep : stratification_ideal_multiplicity.boundary_separation_condition S s S.boundary.length)
    (h_separation_bound : stratification_ideal_multiplicity.boundary_separation_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) :
    covering_data_ideal_sheaf_smooth_resolution q
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
        [divisor_cover_construction.final_ideal_sheaf_data s' (H.comap q)]
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length 0).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) S s
        [divisor_cover_construction.final_ideal_sheaf_data s H] S.boundary.length 0).to_ideal_sheaf_data.toblowup_sequence :=
  (stratification_lift.lift_implies_morphism_exists
    (tower_comap_equality (P := P) (A := A) (closed_ball_in_X := closed_ball_in_X) (S := S) (q := q)
      (s := s) (s' := s') (approximation_admissibility := approximation_admissibility) (locally_finite_type_9 := locally_finite_type_9) (h_locally_finite_type_8 := h_locally_finite_type_8)
      (hinv := hinv) (T := T) (h_nonzero_points_sum := h_nonzero_points_sum) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_comap_bound := h_comap_bound)
      (extend_scheme_def_eq := extend_scheme_def_eq) (h_product_bound_2 := h_product_bound_2) (hVU := hVU)
      (extend_scheme := extend_scheme) (h_extend_scheme_4 := h_extend_scheme_4) (hVU' := hVU')
      (hsep := hsep) (h_separation_bound := h_separation_bound))).some

end tower_comap_pullback

end ideal_sheaf_smooth_resolution

end
