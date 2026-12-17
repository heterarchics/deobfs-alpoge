import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.boundary_step_multiplicity
import Background.resolution_divisor_condition
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.extended_chain_complex
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

structure boundary_comap_preservation : Prop where
  trivial_when_comap_top :
    ∀ (T : torsion_data.{u}) (_hV : T.good_hypotheses) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤ →
      (restricted_ideal_at_boundary_j T j hj).comap h = (ideal_comap_identity T).comap h
  boundary_erase_eq_when_comap_top :
    ∀ (T : torsion_data.{u}) (_hV : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤ →
      torsion_data.equivalent_non_top
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j)))

structure base_case_resolution_data (hres : existence_of_factorization_through_closed_immersion.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) : Prop where
  base_case_data :
    ∀ (T : torsion_data.{u}) (_hV : T.good_hypotheses) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
        (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty →
        ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ →
        ∀ (B' : blowup_sequence Y), B'.length = 0 →
          stratification_lift h B' (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence)
  empty_boundary_base_case :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : blowup_sequence X') (B : blowup_sequence X),
      B'.length = 0 → B.length = 0 → stratification_lift φ B' B
  resolution_2 :
    ∀ (A B : torsion_data.{u}) (φ : A.scheme ⟶ B.scheme) (sc_from_ack_two : A.ultrafilter_limit_homomorphism) (filter_bilinear_form_step : B.ultrafilter_limit_homomorphism),
      stratification_lift φ sc_from_ack_two.toblowup_sequence filter_bilinear_form_step.toblowup_sequence →
      stratification_lift φ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data sc_from_ack_two).toscheme_tower.to_sphereLike
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data filter_bilinear_form_step).toscheme_tower.to_sphereLike

structure inductive_step_resolution_data (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) : Prop where
  resolution_field :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
      (h_equiv_boundary_2 : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
      (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
      (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
      (h_dim_le : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
      (h_multiplicity_bound_3 : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
      (h_finite_multiplicity : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
      (h_j_le_e : j < E'.length)
      (h_vanishing_nonempty_4 : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty)
      (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
      (comap_is_top : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤)
      (h_boundary_eq_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = ⊤),
      stratification_lift
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
        (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (boundary_step_with_provided_data T j hj)).toblowup_sequence
  resolution_data_field :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
      (h_equiv_boundary_2 : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
      (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
      (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
      (h_dim_le : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
      (h_multiplicity_bound_3 : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
      (h_finite_multiplicity : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
      (h_j_le_e : j < E'.length)
      (h_vanishing_nonempty_4 : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty)
      (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
      (h_boundary_eq_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = ⊤),
      stratification_lift
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
          (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
        (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (boundary_step_default T j hj)).toblowup_sequence
  resolution_data :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
      (h_equiv_boundary_2 : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
      (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
      (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
      (h_dim_le : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
      (h_multiplicity_bound_3 : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
      (h_finite_multiplicity : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
      (h_j_le_e : j < E'.length)
      (h_vanishing_nonempty_4 : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty)
      (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
      (comap_is_top : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h ≠ ⊤)
      (h_boundary_eq_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
        (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h),
      stratification_lift
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
          (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
        (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (boundary_step_with_provided_data T j hj)).toblowup_sequence

theorem main_resolution_theorem_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : resolution_inductive_hypotheses.{u}) (approximation_bound_transfer : smooth_implies_flat_class.{u}) (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (j : ℕ) (h_deriv_formula : base_case_resolution_data hres L j)
    (ideal_restriction_norm_bound : inductive_step_resolution_data n L j)
    (h_degree_cond : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (dim_formula : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_25 : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    stratification_lift h
      (((build_resolution_data hres).borel_apply_strict L j
        ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) := by
  classical
  have h_nonzero_conductor : ((T.pullback_structure Y q h).set_boundary E').mult = T.mult := rfl
  by_cases hcs : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  · by_cases hcs' : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty
    · have h_diag_decomposition : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
          = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h :=
        hbc.good_hypotheses_4 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_140 hV'
      have h_noetherian_9 : AlgebraicGeometry.IsNoetherian T.scheme := scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
      have h_is_noetherian : AlgebraicGeometry.IsNoetherian Y :=
        scheme_is_noetherian_ideal_sheaf_boundary_tower ((T.pullback_structure Y q h).set_boundary E') hV'
      have h_flat_5 : AlgebraicGeometry.Flat h := approximation_bound_transfer.smooth_implies_flat T.scheme Y h inferInstance
      rw [construction_compatibility hres L j T,
        construction_compatibility hres L j ((T.pullback_structure Y q h).set_boundary E')]
      rcases h_degree_cond T hV hj hdim hO h_intro_var2 hcs with ⟨morphism_evaluation_at_points, hpr, main_conjunction_third_group_holds, heq⟩ | ⟨morphism_evaluation_at_points, hb, hpr, main_conjunction_third_group_holds, heq⟩
      · rcases h_degree_cond ((T.pullback_structure Y q h).set_boundary E') hV' h_j_le_e dim_formula h_comap_bound h_remainder_25 hcs' with
          ⟨hZ', h_destructured_3, h_step_result, heq'⟩ | ⟨hZ', hb', h_destructured_3, h_step_result, heq'⟩
        · rw [heq, heq', scheme_tower.tow_eq_target,
            scheme_tower.tow_eq_target]
          exact second_deriv_bound.ih_statement_2 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_j_le_e⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
            (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
              (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
            ((boundary_pullback_is_pullback hbc T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
              (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140)).flip)
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_default T j hj))).toscheme_tower
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
              (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))).toscheme_tower
            hpr h_destructured_3
            (h_deriv_formula.resolution_2
              (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) (boundary_step_default T j hj)
              (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
                (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
              (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))
              (L (boundary_step_default T j hj))
              (ideal_restriction_norm_bound.resolution_data_field T hV hdim hO h_intro_var2 hj hcs Y q h hq E' h_sup_le_sup h_intro_140 hV'
                dim_formula h_comap_bound h_remainder_25 h_j_le_e hcs' morphism_evaluation_at_points hZ'))
        · refine absurd ?_ hZ'
          rw [h_diag_decomposition, morphism_evaluation_at_points]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases h_degree_cond ((T.pullback_structure Y q h).set_boundary E') hV' h_j_le_e dim_formula h_comap_bound h_remainder_25 hcs' with
          ⟨hZ', h_destructured_3, h_step_result, heq'⟩ | ⟨hZ', hb', h_destructured_3, h_step_result, heq'⟩
        · have htop : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤ := h_diag_decomposition.symm.trans hZ'
          rw [heq, heq', scheme_tower.tow_eq_target,
            scheme_tower.tow_eq_target]
          refine stratification_lift.mk_covering_transformed ?_ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb htop
          exact second_deriv_bound.ih_statement_2 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_j_le_e⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
            (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
              (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
            ((boundary_pullback_is_pullback hbc T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
              Y h (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140)).flip)
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_with_provided_data T j hj))).toscheme_tower
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
              (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))).toscheme_tower
            hpr h_destructured_3
            (h_deriv_formula.resolution_2
              (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) (boundary_step_with_provided_data T j hj)
              (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
                (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
              (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))
              (L (boundary_step_with_provided_data T j hj))
              (ideal_restriction_norm_bound.resolution_field T hV hdim hO h_intro_var2 hj hcs Y q h hq E' h_sup_le_sup h_intro_140 hV'
                dim_formula h_comap_bound h_remainder_25 h_j_le_e hcs' morphism_evaluation_at_points htop hZ'))
        · have kernel_nonzero : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h ≠ ⊤ := fun hcc => hZ' (h_diag_decomposition.trans hcc)
          have h_place_height_2 : normalized_blowup (𝟙 Y) ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h) :=
            of_comap_boundary hres second_deriv_bound j T Y q h E' hV' hj h_j_le_e h_diag_decomposition
          rw [heq, heq', scheme_tower.tow_eq_target,
            scheme_tower.tow_eq_target,
            scheme_tower.ideal_sheaf_map_well_defined h_diag_decomposition hb' h_place_height_2]
          refine stratification_lift.dia_extend ?_ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb h_place_height_2 kernel_nonzero
          exact second_deriv_bound.ih_statement_2 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_j_le_e⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
            (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
              (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
            ((boundary_pullback_is_pullback hbc T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
              Y h (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140)).flip)
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_with_provided_data T j hj))).toscheme_tower
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
              (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))).toscheme_tower
            hpr h_destructured_3
            (h_deriv_formula.resolution_2
              (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) (boundary_step_with_provided_data T j hj)
              (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
                (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
              (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))
              (L (boundary_step_with_provided_data T j hj))
              (ideal_restriction_norm_bound.resolution_data T hV hdim hO h_intro_var2 hj hcs Y q h hq E' h_sup_le_sup h_intro_140 hV'
                dim_formula h_comap_bound h_remainder_25 h_j_le_e hcs' morphism_evaluation_at_points kernel_nonzero h_diag_decomposition))
    · have hempty : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((build_resolution_data hres).borel_apply_strict L j
          ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence).length = 0 := by
        refine empty_ideal_set_gives_zero_length hres n L j _ hV' dim_formula h_comap_bound h_remainder_25 h_j_le_e ?_
        rw [h_nonzero_conductor]
        exact hempty
      exact h_deriv_formula.base_case_data T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : ideal_sheaf_vanishing_set T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have ring_like_empty : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ := by
      rw [ideal_pullback_eq_preimage hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence).length = 0 :=
      empty_ideal_set_gives_zero_length hres n L j T hV hdim hO h_intro_var2 hj hempty
    have hlen' : (((build_resolution_data hres).borel_apply_strict L j
        ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence).length = 0 := by
      refine empty_ideal_set_gives_zero_length hres n L j _ hV' dim_formula h_comap_bound h_remainder_25 h_j_le_e ?_
      rw [h_nonzero_conductor]
      exact ring_like_empty
    exact h_deriv_formula.empty_boundary_base_case T.scheme Y h _ _ hlen' hlen

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
