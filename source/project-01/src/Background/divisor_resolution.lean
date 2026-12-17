import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_localization_4
import Background.scheme_ideal_sheaf_derivations
import Background.stalk_ideal_germ
import Background.smooth_stratification_ideal
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.closed_flat_pullback
import Background.list_take_sheaf_equiv
import Background.boundary_divisor_smooth
import Background.boundary_component_base_change
import Background.boundary_ideal_trivial
import Background.ideal_sheaf_boundary_erase
import Background.ideal_sheaf_locus_disjointness
import Background.boundary_ideal_sheaf_2
import Background.resolution_divisor_condition
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.resolution_induction
import Background.boundary_resolution
import Background.boundary_ideal_sheaf
import Background.ideal_sheaf_boundary_step
import Background.ideal_sheaf_normalization
import Background.ideal_sheaf_boundary_2
import Background.ideal_sheaf_comap_laws
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem coercion_ideal_sheaf_data_eq_ideal (T : torsion_data.{u}) :
    ideal_sheaf_boundary_tower.ideal_comap_identity T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem ideal_multiplicity_from (T : torsion_data.{u}) (psi_maps_into_b : T.multiplicity_bound_torsion_data_pullback_tower) :
    ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) := psi_maps_into_b

private theorem ideal_multiplicity_relation (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult := by
  intro _
  exact h_intro_var2

private theorem divisor_resolution_main_step (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (h_good_hypotheses_6 : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses)
    (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proper_subscheme_condition) :
    ideal_sheaf_boundary_tower.inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
      (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr s.length := by
  have h_ideal_sheaf_power : ideal_sheaf_power_condition T.base T.stratum_inclusion (ideal_sheaf_boundary_tower.ideal_comap_identity T) T.mult := by
    rw [coercion_ideal_sheaf_data_eq_ideal]
    exact h_intro_var2
  have h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_comap_identity T) := by
    rw [ideal_sheaf_boundary_tower.boundary_comap_identity_eq_self]
    exact hV.tale_covering_3
  have h_j_le_e : j < (ideal_sheaf_boundary_tower.boundary_comap_identity T).length := by
    rw [ideal_sheaf_boundary_tower.boundary_comap_identity_eq_self]
    exact hj
  have exists_index_x : (ideal_sheaf_boundary_tower.boundary_comap_identity T)[j]'h_j_le_e = T.boundary[j]'hj := by
    simp [ideal_sheaf_boundary_tower.boundary_comap_identity_eq_self T]
  have hlen : ((ideal_sheaf_boundary_tower.boundary_comap_identity T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [ideal_sheaf_boundary_tower.boundary_comap_identity_eq_self]
    simp [List.length_eraseIdx, hj]
  have h_diag_approx : List.take (T.boundary.length - 1) ((ideal_sheaf_boundary_tower.boundary_comap_identity T).eraseIdx j)
      = (ideal_sheaf_boundary_tower.boundary_comap_identity T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact ideal_sheaf_boundary_tower.boundary_step_ideal_comap_eq hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
    (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr h_ideal_sheaf_power hV.one_le_mult h_good_hypotheses_6 hlift h_disjoint_surj_2 h_j_le_e exists_index_x
    h_diag_approx s.length le_rfl

theorem divisor_resolution_exists (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) : resolution_induction_structure hres hno := by
  have hlift : subscheme_ideal_sheaf_extension_property.{u} := smooth_ideal_sheaf_induction_main
  exact
    { h_inductive_step_2 := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points h_good_hypotheses_6 inst s hpr
        have := inst
        exact ideal_sheaf_boundary_tower.boundary_main_predicate hres hno hlift T hV
          (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points h_good_hypotheses_6 s hpr
      resolution_inductive_claim := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 inst s hpr
        have := inst
        exact ideal_sheaf_boundary_tower.tower_construction_exists hres hno hlift T hV
          (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points hb h_good_hypotheses_6
          s hpr
          (boundary_divisor_smooth_composition T hV j hj)
          (boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj)
          (boundary_component_support_subset_mult_locus T hV j hj)
          (boundary_divisor_ideal_factorization T hV j hj)
          (ideal_sheaf_boundary_tower.kernel_support_preimage_is_open T j hj
            (ideal_sheaf_boundary_tower.boundary_erase_property T hV j hj))
      ih_statement := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points
        exact ideal_sheaf_boundary_tower.boundary_stratum_validity T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points
      h_multiplicity_bound := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points h_good_hypotheses_6 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact stratum_ideal_bound T.base T.stratum_inclusion T.ideal T.mult T.boundary
          (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr)
          (ideal_sheaf_boundary_tower.boundary_main_predicate hres hno hlift T hV
            (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points h_good_hypotheses_6
            s hpr)
          (ideal_multiplicity_from T psi_maps_into_b) i
          (by rw [ideal_sheaf_boundary_tower.boundary_subscheme_length_preserved]; exact hi) x
      multiplicity_bound_2 := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact stratum_ideal_bound T.base T.stratum_inclusion T.ideal T.mult T.boundary
          (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr))
          (ideal_sheaf_boundary_tower.tower_construction_exists hres hno hlift T hV
            (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points hb h_good_hypotheses_6
            s hpr
            (boundary_divisor_smooth_composition T hV j hj)
            (boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj)
            (boundary_component_support_subset_mult_locus T hV j hj)
            (boundary_divisor_ideal_factorization T hV j hj)
            (ideal_sheaf_boundary_tower.kernel_support_preimage_is_open T j hj
              (ideal_sheaf_boundary_tower.boundary_erase_property T hV j hj)))
          (ideal_multiplicity_from T psi_maps_into_b) i
          (by rw [scheme_tower.dia_extend_length, ideal_sheaf_boundary_tower.boundary_subscheme_length_preserved]; exact hi) x
      locus_disjoint_kernel_support_inductive := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points h_good_hypotheses_6 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locally_finite_type_13
        have h_divisor_resolution := divisor_resolution_main_step hres hno hlift T hV h_intro_var2 j hj h_good_hypotheses_6 s hpr
        exact ideal_sheaf_boundary_tower.locus_disjoint_kernel_support_inductive hres hno T j hj s hpr
          (fun i hi => h_divisor_resolution.divisibility_from_inductive_step i hi) hempty
      locus_disjoint_kernel_support_extend := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locally_finite_type_13
        obtain ⟨U₀, hU, hsupp, h_support_bound_3, hinv⟩ :=
          ideal_sheaf_boundary_tower.existence_of_closed_set hres hno hlift T hV
            (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points hb h_good_hypotheses_6
            s hpr
            (boundary_divisor_smooth_composition T hV j hj)
            (boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj)
            (boundary_component_support_subset_mult_locus T hV j hj)
            (boundary_divisor_ideal_factorization T hV j hj)
            (ideal_sheaf_boundary_tower.kernel_support_preimage_is_open T j hj
              (ideal_sheaf_boundary_tower.boundary_erase_property T hV j hj))
        exact ideal_sheaf_boundary_tower.locus_disjoint_kernel_support_extend hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).divisibility_from_inductive_step i hi)
          (ideal_sheaf_boundary_tower.tower_ideal_step_one hres hno T j hj hb s hpr) hempty
      ih_statement_2 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact closed_immersion_flat_pullback_relation_b hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      h_morphism_compat := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact closed_immersion_flat_pullback_relation_a hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      h_multiplicity_bound_4 := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points h_good_hypotheses_6 inst s hpr i hi
        have := inst
        exact ideal_sheaf_boundary_tower.boundary_main_comap_recovery hres hno hlift T hV
          (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points h_good_hypotheses_6
          s hpr i hi
      multiplicity_bound := by
        intro T hV psi_maps_into_b h_intro_var2 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 inst s hpr i hi
        have := inst
        exact ideal_sheaf_boundary_tower.tower_ideal_comap_recovers_s hres hno hlift T hV
          (ideal_multiplicity_from T psi_maps_into_b) (ideal_multiplicity_relation T hV h_intro_var2) j hj morphism_evaluation_at_points hb h_good_hypotheses_6
          s hpr
          (boundary_divisor_smooth_composition T hV j hj)
          (boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj)
          (boundary_component_support_subset_mult_locus T hV j hj)
          (boundary_divisor_ideal_factorization T hV j hj)
          (ideal_sheaf_boundary_tower.kernel_support_preimage_is_open T j hj
            (ideal_sheaf_boundary_tower.boundary_erase_property T hV j hj))
          i hi
      good_hypotheses_11 := by
        intro T hV L _ _ f hV' j hj hj'
        exact boundary_component_field_extension_base_change T hV L f hV' j hj hj'
      good_hypotheses_implies := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact boundary_component_smooth_base_change T hV Y q h hq hV' j hj hj'
      boundary_ideal_trivial_at_multiplicity_one := by
        intro T hV j hj J hm ideal_restriction_norm_bound h_push_eq_2
        exact ideal_sheaf_boundary_tower.boundary_ideal_trivial_at_multiplicity_one T hV j hj J hm ideal_restriction_norm_bound h_push_eq_2 }

end ideal_sheaf_smooth_resolution

end
