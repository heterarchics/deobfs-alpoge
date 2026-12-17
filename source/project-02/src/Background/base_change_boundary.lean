import Mathlib
import Background.blowup_factorization
import Background.filtration_nontrivial_index
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.ideal_sheaf_support_5
import Background.pullback_naturality
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.boundary_step_multiplicity
import Background.resolution_divisor_condition
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

noncomputable abbrev pullback_fst_specialization_map (T : torsion_data.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.stratum_inclusion (ideal_sheaf_smooth_resolution.spec_map_of_field_hom T.base K f)

theorem boundary_element_comap_pullback (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData) (h_j_le_e : j < E'.length)
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary) :
    E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap (pullback_fst_specialization_map T K f) := by
  have hj' : j < (T.base_change_along_field_ext K f).boundary.length := by
    have h := congrArg List.length h_intro_134
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, h_j_le_e⟩ = (T.base_change_along_field_ext K f).boundary.get ⟨j, hj'⟩ :=
    list_take_succ_eq_get_eq_public E' (T.base_change_along_field_ext K f).boundary j h_intro_134 h_j_le_e hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (pullback_fst_specialization_map T K f)) T.boundary).length),
      (List.map (fun D => D.comap (pullback_fst_specialization_map T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (pullback_fst_specialization_map T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure base_change_compatibility_ideal_sheaf_smooth_resolution : Prop where
  compatibility_x :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData) (m : ℕ),
      ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal m =
        (pullback_fst_specialization_map T K f) ⁻¹' ideal_sheaf_vanishing_set T.ideal m
  base_change_compat_4 :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (pullback_fst_specialization_map T K f)
  surjective_proj :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (pullback_fst_specialization_map T K f)
  base_change_compat_2 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary →
        ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses →
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
          (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f)

structure boundary_step_preservation (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) : Prop where
  top_case :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_3 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
      (h_equiv_boundary_2 : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
      (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
      (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
      (h_dim_le : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
      (h_multiplicity_bound_3 : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
      (h_finite_multiplicity : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
      (h_j_le_e : j < E'.length)
      (h_vanishing_nonempty_4 : (ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal T.mult).Nonempty)
      (ideal_ne_top : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
      (h_boundary_eq_top : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e = ⊤),
      morphism_respects_complexes
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
          (ideal_sheaf_boundary_tower.boundary_comap_identity T) (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
          (E'.get ⟨j, h_j_le_e⟩) (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
        (L (ideal_sheaf_boundary_tower.boundary_step_default ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).toblowup_sequence
  nontrivial_case :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_3 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
      (h_vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
      (h_equiv_boundary_2 : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
      (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
      (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
      (h_dim_le : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
      (h_multiplicity_bound_3 : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
      (h_finite_multiplicity : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
      (h_j_le_e : j < E'.length)
      (h_vanishing_nonempty_4 : (ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal T.mult).Nonempty)
      (ideal_ne_top : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
      (h_boundary_eq_top : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f)),
      morphism_respects_complexes
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
          (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) (T.base_change_along_field_ext K f).scheme
          (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
          (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)).toblowup_sequence
        (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)).toblowup_sequence

theorem base_change_relation_transfer (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (base_change_compat : base_change_compatibility_ideal_sheaf_smooth_resolution.{u}) (n : ℕ)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (ideal_restriction_norm_bound : boundary_step_preservation n L j)
    (torsion_boundary_prop : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (dim_formula : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_19 : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    morphism_respects_complexes (pullback_fst_specialization_map T K f)
      (((build_resolution_data hres).borel_apply_strict L j ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  have scheme_noetherian : AlgebraicGeometry.IsNoetherian ((T.base_change_along_field_ext K f).set_boundary E').scheme :=
    ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.base_change_along_field_ext K f).scheme := scheme_noetherian
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.stratum_inclusion (spec_map_of_field_hom T.base K f)) := scheme_noetherian
  have : AlgebraicGeometry.Flat (pullback_fst_specialization_map T K f) := base_change_compat.base_change_compat_4 T K f
  have : AlgebraicGeometry.Flat
      (show (T.base_change_along_field_ext K f).scheme ⟶ T.scheme from pullback_fst_specialization_map T K f) :=
    base_change_compat.base_change_compat_4 T K f
  have : AlgebraicGeometry.Flat
      (show ((T.base_change_along_field_ext K f).set_boundary E').scheme ⟶ T.scheme from
        pullback_fst_specialization_map T K f) := base_change_compat.base_change_compat_4 T K f
  have surjective_2 : AlgebraicGeometry.Surjective (pullback_fst_specialization_map T K f) :=
    base_change_compat.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.base_change_along_field_ext K f).scheme ⟶ T.scheme from pullback_fst_specialization_map T K f) :=
    base_change_compat.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.base_change_along_field_ext K f).set_boundary E').scheme ⟶ T.scheme from
        pullback_fst_specialization_map T K f) := base_change_compat.surjective_proj T K f
  have h_nonzero_conductor : ((T.base_change_along_field_ext K f).set_boundary E').mult = T.mult := by
    rw [torsion_data.extend_mult_eq, torsion_data.base_change_mult_eq]
  have ideal_sheaf_vanishing_3 : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal T.mult =
      (pullback_fst_specialization_map T K f) ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult :=
    base_change_compat.compatibility_x T hV K f E' T.mult
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have ideal_sheaf_vanishing : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
        ((T.base_change_along_field_ext K f).set_boundary E').mult = ∅ := by
      rw [h_nonzero_conductor, ideal_sheaf_vanishing_3, hcs]
      exact Set.preimage_empty
    exact morphism_respects_complexes.respects_complex_length_zero _ _ _
      (empty_ideal_set_gives_zero_length hres n L j _ hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e ideal_sheaf_vanishing)
      (empty_ideal_set_gives_zero_length hres n L j T hV hdim hO h_intro_var2 hj hcs)
  · have vanishing_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have h_nonempty_2 : (ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal T.mult).Nonempty := by
      rw [ideal_sheaf_vanishing_3]
      exact vanishing_nonempty.preimage surjective_2.surj
    have hcs' : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
        ((T.base_change_along_field_ext K f).set_boundary E').mult ≠ ∅ := by
      rw [h_nonzero_conductor]
      exact Set.nonempty_iff_ne_empty.1 h_nonempty_2
    have hpre : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f) :=
      base_change_compat.base_change_compat_2 T hV K f E' h_sup_le_sup j hj h_j_le_e h_intro_134 hV'
    rw [construction_compatibility hres L j ((T.base_change_along_field_ext K f).set_boundary E'),
      construction_compatibility hres L j T]
    rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound_2 L j T hV hj hO h_intro_var2 hcs with
      ⟨morphism_evaluation_at_points, hpr, h_kernel_nonzero_6, heq⟩ | ⟨morphism_evaluation_at_points, hb, hpr, h_kernel_nonzero_6, heq⟩
    · have hZ' : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e = ⊤ := by
        rw [hpre, morphism_evaluation_at_points]
        simp
        rfl
      rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound_2 L j ((T.base_change_along_field_ext K f).set_boundary E')
          hV' h_j_le_e h_comap_bound h_remainder_19 hcs' with ⟨-, pr_eq_all, h_eq2_2, heq2⟩ | ⟨hZ2, -⟩
      · have h_psi_sub_deriv := ideal_restriction_norm_bound.top_case T hV hdim hO h_intro_var2 hj vanishing_nonempty K f E' h_sup_le_sup
          h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e h_nonempty_2 morphism_evaluation_at_points hZ'
        have h_morphism_respects := morphism_respects_complexes.of_ideal_sheaf_data
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) (T.base_change_along_field_ext K f).scheme
            (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
            (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
          (L (ideal_sheaf_boundary_tower.boundary_step_default ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e))
          (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) h_psi_sub_deriv
        rw [heq h_kernel_nonzero_6, heq2 h_eq2_2, scheme_tower.tow_eq_target,
          scheme_tower.tow_eq_target]
        exact second_deriv_bound_2.h_morphism_compat T.scheme (T.base_change_along_field_ext K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_j_le_e⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι
          (pullback_fst_specialization_map T K f)
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) (T.base_change_along_field_ext K f).scheme
            (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
            (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
          ((ideal_sheaf_boundary_tower.boundary_pullback_is_pullback hbc T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) (T.base_change_along_field_ext K f).scheme
            (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
            (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134)).flip)
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
            (L (ideal_sheaf_boundary_tower.boundary_step_default ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e))).toscheme_tower
          hpr pr_eq_all h_morphism_respects
      · exact absurd hZ' hZ2
    · have hZ' : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e ≠ ⊤ := by
        rw [hpre]
        exact ideal_sheaf_boundary_tower.comap_ne_top_of_surjective hbc (pullback_fst_specialization_map T K f)
          (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) morphism_evaluation_at_points
      rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound_2 L j ((T.base_change_along_field_ext K f).set_boundary E')
          hV' h_j_le_e h_comap_bound h_remainder_19 hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, pr_eq_all, h_eq2_2, heq2⟩
      · exact absurd hZ2 hZ'
      · have h_psi_sub_deriv := ideal_restriction_norm_bound.nontrivial_case T hV hdim hO h_intro_var2 hj vanishing_nonempty K f E' h_sup_le_sup
          h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e h_nonempty_2 morphism_evaluation_at_points hpre
        have h_morphism_respects := morphism_respects_complexes.of_ideal_sheaf_data
          (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
            (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) (T.base_change_along_field_ext K f).scheme
            (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
            (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
          (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e))
          (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) h_psi_sub_deriv
        have key : morphism_respects_complexes (pullback_fst_specialization_map T K f)
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists
              ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e))
              pr_eq_all).to_sphereLike
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj)) hpr).to_sphereLike :=
          second_deriv_bound_2.h_morphism_compat T.scheme (T.base_change_along_field_ext K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_j_le_e⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_j_le_e⟩).subschemeι
            (pullback_fst_specialization_map T K f)
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) (T.base_change_along_field_ext K f).scheme
              (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
              (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134))
            ((ideal_sheaf_boundary_tower.boundary_pullback_is_pullback hbc T j hj
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)
              (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f) (E'.get ⟨j, h_j_le_e⟩)
              (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134)).flip)
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj))).toscheme_tower
            (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data ((T.base_change_along_field_ext K f).set_boundary E') j
                h_j_le_e))).toscheme_tower
            hpr pr_eq_all h_morphism_respects
        have hb2' : normalized_blowup (𝟙 ((T.base_change_along_field_ext K f).set_boundary E').scheme)
            (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e) := hb2
        rw [hpre] at hb2'
        rw [heq h_kernel_nonzero_6, heq2 h_eq2_2, scheme_tower.tow_eq_target,
          scheme_tower.tow_eq_target,
          scheme_tower.ideal_sheaf_map_well_defined hpre hb2 hb2'
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists
              ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)) pr_eq_all)]
        exact key.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb hb2'

theorem base_change_strong_relation_transfer (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (base_change_compat : base_change_compatibility_ideal_sheaf_smooth_resolution.{u}) (n : ℕ)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (ideal_restriction_norm_bound : boundary_step_preservation n L j)
    (h_degree_cond : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj)
    (multiplicity_bound_4 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower →
      T.finite_type_multiplicity_condition hV.locally_finite_type_13 → j < T.boundary.length →
      ∀ i, i < ((build_resolution_data hres).borel_apply_strict L j T).length →
        ((((build_resolution_data hres).borel_apply_strict L j T).center i).support.carrier).Nonempty)
    (h_blowup_seq_prop : ∀ (Y : Scheme.{u}) (s : blowup_sequence Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.cover_refinement.filtration_isomorphic s)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (dim_formula : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_19 : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    stratification_lift (pullback_fst_specialization_map T K f)
      (((build_resolution_data hres).borel_apply_strict L j ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) := by
  have hstrict := base_change_relation_transfer hres second_deriv_bound_2 hbc base_change_compat n L j ideal_restriction_norm_bound h_degree_cond
    T hV hdim hO h_intro_var2 hj K f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e
  refine hstrict.weak_morphism_implies_morphism.lift_equiv_trans ?_
  refine h_blowup_seq_prop _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
    (multiplicity_bound_4 ((T.base_change_along_field_ext K f).set_boundary E') hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e i hi)

end ideal_sheaf_smooth_resolution
