import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.boundary_step_multiplicity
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

private theorem divisor_condition_preserved_under_morphism {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : blowup_sequence X')
    (B : blowup_sequence X) (h : morphism_respects_complexes φ B' B) :
    morphism_respects_complexes φ (scheme_tower.to_diagram B').to_sphereLike (scheme_tower.to_diagram B).to_sphereLike := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have inverse_in_a_prime : (scheme_tower.to_diagram B').to_sphereLike.length = B'.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.to_diagram_length]
  have valuation_bound_13 : (scheme_tower.to_diagram B).to_sphereLike.length = B.length := by
    rw [scheme_tower.to_sphereLike_length, scheme_tower.to_diagram_length]
  refine ⟨by rw [inverse_in_a_prime, valuation_bound_13, hlen], fun i hi => σ i (hi.trans_eq inverse_in_a_prime), ?_, ?_, ?_⟩
  · simp only [scheme_tower.to_sphereLike_isoZero, scheme_tower.shift_iso_zero_eq_original_iso_zero]
    exact h0
  · intro i hi
    simp only [scheme_tower.to_sphereLike_map, scheme_tower.shift_map_eq_original_map]
    exact hpb i (hi.trans_eq inverse_in_a_prime)
  · intro i hi
    simp only [scheme_tower.to_sphereLike_center, scheme_tower.shift_center_eq_original_center]
    exact hc i (hi.trans_eq inverse_in_a_prime)

theorem morphism_respects_complexes.of_ideal_sheaf_data {A B : torsion_data.{u}} (φ : A.scheme ⟶ B.scheme)
    (sc_from_ack_two : A.ultrafilter_limit_homomorphism) (filter_bilinear_form_step : B.ultrafilter_limit_homomorphism)
    (h : morphism_respects_complexes φ sc_from_ack_two.toblowup_sequence filter_bilinear_form_step.toblowup_sequence) :
    morphism_respects_complexes φ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data sc_from_ack_two).toscheme_tower.to_sphereLike
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data filter_bilinear_form_step).toscheme_tower.to_sphereLike := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.tower_of_transform_eq_original sc_from_ack_two,
    deformation_data_ideal_sheaf_smooth_resolution.tower_of_transform_eq_original filter_bilinear_form_step]
  exact divisor_condition_preserved_under_morphism φ _ _ h

theorem scheme_tower.ideal_sheaf_map_well_defined {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (h_transform_inv_cancel : Z = Z')
    (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (hZ' : normalized_blowup (𝟙 X) Z') (d : scheme_tower X) :
    (scheme_tower.dia_extend Z morphism_evaluation_at_points d).to_sphereLike = (scheme_tower.dia_extend Z' hZ' d).to_sphereLike := by
  subst h_transform_inv_cancel
  rfl

structure smooth_implies_flat_class : Prop where
  smooth_implies_flat : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace ideal_sheaf_boundary_tower

structure inductive_tower_divisor_condition (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) : Prop where
  top_case :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      morphism_respects_complexes
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
          (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
        (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (boundary_step_default T j hj)).toblowup_sequence
  nontrivial_case :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      (h_boundary_eq_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
        (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h),
      morphism_respects_complexes
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h (E'.get ⟨j, h_j_le_e⟩)
          (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
        (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (boundary_step_with_provided_data T j hj)).toblowup_sequence

def resolution_step_definition (hres : existence_of_factorization_through_closed_immersion.{u}) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ ∧
      ∃ (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_default T j hj))).proper_subscheme_condition)
        (main_conjunction_third_group_holds : (boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj (ideal_comap_identity T)
            (boundary_comap_identity T) (L (boundary_step_default T j hj)) hpr).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
        hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j =
          ((boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj (ideal_comap_identity T)
              (boundary_comap_identity T) (L (boundary_step_default T j hj)) hpr).build_tower_object
              T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data) ∨
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ ∧
      ∃ (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_with_provided_data T j hj))).proper_subscheme_condition)
        (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj (restricted_ideal_at_boundary_j T j hj)
              (restricted_boundary_at_j T j hj) (L (boundary_step_with_provided_data T j hj)) hpr)).tower_conditions
            T.stratum_inclusion T.ideal T.mult T.boundary),
        hensel_derivative_val_one_factorization hres noetherian_preservation_instance_exists T (fun S _ => L S) j =
          ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj (restricted_ideal_at_boundary_j T j hj)
                (restricted_boundary_at_j T j hj) (L (boundary_step_with_provided_data T j hj)) hpr)).build_tower_object
              T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data)

theorem resolution_preserves_divisor_condition (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : resolution_inductive_hypotheses.{u}) (approximation_bound_transfer : smooth_implies_flat_class.{u}) (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (j : ℕ) (ideal_restriction_norm_bound : inductive_tower_divisor_condition n L j)
    (h_degree_cond : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (h_intro_140 : List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary)
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (dim_formula : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.pullback_structure Y q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_25 : ((T.pullback_structure Y q h).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    morphism_respects_complexes h
      (((build_resolution_data hres).borel_apply_strict L j
        ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.pullback_structure Y q h).set_boundary E').scheme :=
    scheme_is_noetherian_ideal_sheaf_boundary_tower _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := scheme_is_noetherian_ideal_sheaf_boundary_tower _ hV'
  have : AlgebraicGeometry.Flat h := approximation_bound_transfer.smooth_implies_flat T.scheme Y h inferInstance
  rw [construction_compatibility hres L j ((T.pullback_structure Y q h).set_boundary E'),
    construction_compatibility hres L j T]
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have h_bounded_dep_2 : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [ideal_pullback_eq_preimage hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists
        ((T.pullback_structure Y q h).set_boundary E') (fun S _ => L S) j h_j_le_e h_bounded_dep_2,
      boundary_empty_ideal_fallback hres noetherian_preservation_instance_exists T
        (fun S _ => L S) j hj hcs]
    exact morphism_respects_complexes.respects_complex_length_zero h _ _ rfl rfl
  · have vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have h_nonempty_3 : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := vanishing_nonempty
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [ideal_pullback_eq_preimage hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
        = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h :=
      hbc.good_hypotheses_4 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_140 hV'
    have h_mul_le_16 := h_degree_cond T hV hj hdim hO h_intro_var2 vanishing_nonempty
    have h_boundary_result := h_degree_cond ((T.pullback_structure Y q h).set_boundary E') hV' h_j_le_e dim_formula h_comap_bound h_remainder_25 h_nonempty_3
    unfold resolution_step_definition at h_mul_le_16 h_boundary_result
    rcases h_mul_le_16 with ⟨morphism_evaluation_at_points, hpr, h_tower_conditions, reduce_polynomial_identity_to_S⟩ | ⟨morphism_evaluation_at_points, hb, hpr, h_tower_conditions, reduce_polynomial_identity_to_S⟩
    · rcases h_boundary_result with ⟨hZ', h_destructured_3, h_case_2, h_index_bound_3⟩ | ⟨hZ', term_zxaqeb, second_case_hyp, h_case_2, h_second_case⟩
      · rw [reduce_polynomial_identity_to_S, h_index_bound_3, scheme_tower.tow_eq_target,
          scheme_tower.tow_eq_target]
        exact second_deriv_bound.h_morphism_compat _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h (E'.get ⟨j, h_j_le_e⟩)
            (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
          ((boundary_pullback_is_pullback hbc T j hj (ideal_comap_identity T) (boundary_comap_identity T) Y h
            (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140)).flip)
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_default T j hj))).toscheme_tower
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (L (boundary_step_default ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))).toscheme_tower
          hpr h_destructured_3
          (morphism_respects_complexes.of_ideal_sheaf_data _ _ _
            (ideal_restriction_norm_bound.top_case T hV hdim hO h_intro_var2 hj vanishing_nonempty Y q h hq E' h_sup_le_sup h_intro_140
              hV' dim_formula h_comap_bound h_remainder_25 h_j_le_e h_nonempty_3 morphism_evaluation_at_points hZ'))
      · exfalso
        have htc : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤ := by
          rw [morphism_evaluation_at_points]
          simp
        exact hZ' (hpre.trans htc)
    · rcases h_boundary_result with ⟨hZ', second_case_hyp, h_case_2, h_second_case⟩ | ⟨h_boundary_eq_top, hb', h_destructured_3, h_case_2, h_index_bound_3⟩
      · have hcontra : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_top_of_surjective hbc                  h (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) morphism_evaluation_at_points)
      · rw [reduce_polynomial_identity_to_S, h_index_bound_3, scheme_tower.tow_eq_target,
          scheme_tower.tow_eq_target]
        have h_b_elem : normalized_blowup (𝟙 Y) ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h) :=
          of_comap_boundary hres second_deriv_bound j T Y q h E' hV' hj h_j_le_e hpre
        have h_applied_lemma_2 := second_deriv_bound.h_morphism_compat _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι h
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
            (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140))
          ((boundary_pullback_is_pullback hbc T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) Y h
            (E'.get ⟨j, h_j_le_e⟩) (boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_140)).flip)
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (boundary_step_with_provided_data T j hj))).toscheme_tower
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e))).toscheme_tower
          hpr h_destructured_3
          (morphism_respects_complexes.of_ideal_sheaf_data _ _ _
            (ideal_restriction_norm_bound.nontrivial_case T hV hdim hO h_intro_var2 hj vanishing_nonempty Y q h hq E' h_sup_le_sup h_intro_140
              hV' dim_formula h_comap_bound h_remainder_25 h_j_le_e h_nonempty_3 morphism_evaluation_at_points hpre))
        have key := h_applied_lemma_2.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb h_b_elem
        rw [scheme_tower.ideal_sheaf_map_well_defined hpre hb' h_b_elem
          (boundary_subscheme_construction hres noetherian_preservation_instance_exists
            ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
            (restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
            (restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
            (L (boundary_step_with_provided_data ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)) h_destructured_3)]
        exact key

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
