import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.kernel_support_schemes
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.resolution_inductive_hypotheses_2
import Background.list_take_sheaf_equiv
import Background.boundary_divisor_smooth
import Background.ideal_chain_preservation
import Background.base_change_boundary
import Background.ideal_sheaf_preimage
import Background.inductive_tower_preservation
import Background.scheme_comap_boundary
import Background.boundary_truncation_ideal
import Background.ideal_sheaf_boundary_erase
import Background.divisor_resolution
import Background.subscheme_pullback_morphism
import Background.boundary_resolution_tower
import Background.blown_up_divisor_projection
import Background.ideal_sheaf_iterate_boundary
import Background.ideal_sheaf_resolution_2
import Background.boundary_ideal_sheaf_2
import Background.ideal_sheaf_equiv_preservation
import Background.smooth_pullback_ideal
import Background.diagram_sequence_construction
import Background.krull_dim_subscheme
import Background.boundary_subscheme_construction
import Background.resolution_induction
import Background.ideal_sheaf_boundary_3
import Background.boundary_resolution
import Background.scheme_morphism_properties
import Background.kernel_closed_immersion
import Background.resolution_sheaf_data
import Background.ideal_tower_pullback
import Background.multiplicity_computation_comap
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_dim_invariant
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem boundary_factorization : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := boundary_divisor_ideal_factorization T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact left_kernel_of_one_minus_eps

private theorem ideal_pullback_compatibility_holds : ideal_pullback_compatibility.{u} := by
  delta ideal_pullback_compatibility
  exact fun T hT X' π Z hπ x' hx' A =>
    multiplicity_computation_via_comap T hT Z X' π hπ x' hx' A

private theorem resolution_inductive_hypotheses_from_data (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists) :
    ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_proper_ideal_surjective
  · intro T hV Y q h inst hq m
    exact ideal_sheaf_boundary_tower.ideal_comap_smooth_commutes T hV Y q h hq m
  · exact ideal_sheaf_boundary_tower.subscheme_comap_is_pullback
  · exact ideal_sheaf_boundary_tower.smooth_pullback_base_change
  · exact ideal_sheaf_boundary_tower.smooth_base_change_ideal_sheaf_boundary_tower boundary_factorization boundary_divisor_property_ideal_sheaf_smooth_resolution_3
  · exact ideal_sheaf_boundary_tower.boundary_erase_smooth_base_change boundary_factorization
      boundary_divisor_property_ideal_sheaf_smooth_resolution_3
  · exact ideal_sheaf_boundary_tower.ideal_comap_smooth_indexed_agreement_no_hno second_deriv_bound_2

private theorem base_change_compatibility_from_data (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists) :
    base_change_compatibility_ideal_sheaf_smooth_resolution.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact ideal_sheaf_preimage_compatibility T hV K f E' m
  · exact fiber_over_field_is_flat
  · exact fiber_over_field_is_surjective
  · exact boundary_compatibility_with_base_change second_deriv_bound_2 torsion_data.trivial_instance_boundary_preservation

private theorem structural_axioms_for_inductive_step_hold : ideal_sheaf_boundary_tower.structural_axioms_for_inductive_step.{u} := by
  refine ⟨comap_of_composition, fiber_over_field_preserves_proper_ideal, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' h_j_le_e hD I₀ E₀ I₀' w_target hI hE
    obtain ⟨E'', e, hs, transcendence_basis_implies_intermediate_field_generation, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ :=
      ideal_sheaf_boundary_tower.boundary_modification_smooth_surjective T j hj K f E' h_j_le_e hD I₀ E₀ I₀' w_target hI hE
    exact ⟨E'', e, hs, transcendence_basis_implies_intermediate_field_generation, h1.symm, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩
  · intro T K inst1 inst2 f E'
    exact ideal_commutation_with_base_change T K f E'
  · intro T j hj K inst1 inst2 f E' h_sup_le_sup h_intro_134 h_j_le_e
    exact ideal_sheaf_boundary_tower.boundary_erase_preserves_relation_over_field T j hj K f E' h_sup_le_sup h_intro_134 h_j_le_e
  · intro T hV hO j hj K inst1 inst2 f E' h_sup_le_sup h_j_le_e h_intro_134 hV' hpre
    exact ideal_sheaf_boundary_tower.fiber_base_change boundary_factorization boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV
      hO j hj K f E' h_sup_le_sup.symm h_j_le_e h_intro_134 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' h_sup_le_sup h_j_le_e h_intro_134 hV' hpre
    exact ideal_sheaf_boundary_tower.boundary_erase_fiber_base_change boundary_factorization boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV hO
      j hj K f E' h_sup_le_sup.symm h_j_le_e h_intro_134 hV' hpre

private theorem boundary_comap_preservation_holds : ideal_sheaf_boundary_tower.boundary_comap_preservation.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact ideal_sheaf_boundary_tower.trivial_when_comap_top boundary_factorization
      boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact ideal_sheaf_boundary_tower.boundary_erase_eq_when_comap_top boundary_factorization
      boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV j hj Y h htop

private theorem boundary_construction_properties_from_data (hres : existence_of_factorization_through_closed_immersion.{u}) :
    boundary_construction_properties_ideal_sheaf_smooth_resolution_3 hres noetherian_preservation_instance_exists := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact ideal_sheaf_boundary_tower.kernel_support_preimage_is_open T j hj
      (ideal_sheaf_boundary_tower.boundary_erase_property T hV j hj)
  · intro T inst j hj s hpr main_conjunction_third_group_holds
    exact ideal_sheaf_boundary_tower.ker_boundary_step_zero hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds
  · intro T inst j hj hb s hpr main_conjunction_third_group_holds
    exact ideal_sheaf_boundary_tower.ker_boundary_step_zero_comap hres noetherian_preservation_instance_exists T j hj hb s hpr
      main_conjunction_third_group_holds
  · intro T hV j hj S
    exact ideal_sheaf_boundary_tower.boundary_comap_condition_ideal_sheaf_boundary_tower_3 T hV j hj S
  · intro T inst j hj s hpr main_conjunction_third_group_holds t ht
    exact ideal_sheaf_boundary_tower.chain_step_subset_boundary_preimage hres noetherian_preservation_instance_exists T j hj s hpr
      main_conjunction_third_group_holds t ht
  · intro T inst j hj hb s hpr main_conjunction_third_group_holds t ht
    exact ideal_sheaf_boundary_tower.extended_chain_step_subset_boundary_preimage hres noetherian_preservation_instance_exists T j hj hb s
      hpr main_conjunction_third_group_holds t ht
  · intro T hV
    exact ideal_sheaf_boundary_tower.mult_is_at_least_one T hV
  · intro T hV psi_maps_into_b h_intro_var2 j hj hpre ideal_restriction_norm_bound inst s hpr main_conjunction_third_group_holds t ht
    exact ideal_sheaf_boundary_tower.boundary_step_surjectivity hres noetherian_preservation_instance_exists T hV
      psi_maps_into_b h_intro_var2 j hj hpre ideal_restriction_norm_bound s hpr main_conjunction_third_group_holds t ht
  · intro T hV psi_maps_into_b h_intro_var2 j hj kernel_nonzero hb ideal_restriction_norm_bound inst s hpr main_conjunction_third_group_holds t ht
    exact ideal_sheaf_boundary_tower.kernel_in_support_of_projection hres noetherian_preservation_instance_exists
      ideal_pullback_compatibility_holds T hV psi_maps_into_b j hj hb ideal_restriction_norm_bound s hpr main_conjunction_third_group_holds
      (fun t _ => ideal_sheaf_boundary_tower.boundary_subscheme_proj_commutes hres
        noetherian_preservation_instance_exists T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
        (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr t) t ht
  · intro T inst j hj s hpr main_conjunction_third_group_holds t
    exact ideal_sheaf_boundary_tower.eval_decompose_via_construction hres noetherian_preservation_instance_exists T j hj s hpr main_conjunction_third_group_holds t
  · intro T inst j hj hb s hpr main_conjunction_third_group_holds t
    exact ideal_sheaf_boundary_tower.eval_decompose_shifted_index hres noetherian_preservation_instance_exists T j hj hb s hpr main_conjunction_third_group_holds t
  · intro X Y f inst I
    exact kernel_support_subset I.subschemeι f
  · intro T hV j hj
    exact ideal_sheaf_boundary_tower.support_subset_boundary_support T j hj

private theorem resolution_inductive_hypothesis_from_data (hres : existence_of_factorization_through_closed_immersion.{u}) :
    resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution hres noetherian_preservation_instance_exists :=
  (divisor_resolution_exists hres noetherian_preservation_instance_exists).resolution_structure_implies_resolution

theorem resolution_main_property_from_data (hres : existence_of_factorization_through_closed_immersion.{u}) :
    ideal_sheaf_boundary_tower.resolution_inductive_hypothesis_ideal_sheaf_boundary_tower hres := by
  have construction_bound := resolution_inductive_hypothesis_from_data hres
  have second_deriv_bound_2 := construction_bound.tocorrelation_vanishing_condition
  refine
    { h_valid_tower := ?_
      baseChange := resolution_inductive_hypotheses_from_data hres second_deriv_bound_2
      smooth_implies_flat_2 := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      comap_pres := boundary_comap_preservation_holds
      number_field_height_lemmas_conjunction := base_change_compatibility_from_data hres second_deriv_bound_2
      inductive_hypothesis_bundle_is_theorem := ideal_sheaf_boundary_tower.inductive_hypothesis_bundle_is_theorem
      inductive_axioms := structural_axioms_for_inductive_step_hold
      core := construction_bound
      boundary_construction_prop := boundary_construction_properties_from_data hres }
  intro L j T hV hj Y q h inst hq E' hV' kernel_nonzero hempty B' hB'
  exact chain_ideal_membership.smooth_inductive_step_empty_ideal hres L j T hV hj Y q h hq E' hV'
    kernel_nonzero hempty B' hB'

theorem resolution_witness_construction (hres : existence_of_factorization_through_closed_immersion.{u}) :
    resolution_inductive_conditions hres noetherian_preservation_instance_exists :=
  (resolution_main_property_from_data hres).tocorrelation_vanishing_condition

theorem stratification_step_strict_dimension (hres : existence_of_factorization_through_closed_immersion.{u}) :
    ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L O →
      ∀ (j : ℕ),
        boundary_step_inductive_hypothesis (fun d => d ≤ n) j ((build_resolution_data hres).borel_apply_strict L j) L :=
  resolution_hypothesis_filtration_bound hres (resolution_main_property_from_data hres)

theorem stratification_full_opaque_property (hres : existence_of_factorization_through_closed_immersion.{u}) :
    ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L O →
      concatenation_compatibility (fun d => d ≤ n) fun j => (build_resolution_data hres).borel_apply_strict L j :=
  resolution_hypothesis_filtration_convergence hres (resolution_main_property_from_data hres)

end ideal_sheaf_smooth_resolution
