import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering_2
import Background.closed_immersion_pullback
import Background.ideal_sheaf_local_span
import Background.etale_ideal_chain_extension
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.specialization_ideal_sheaf
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.smooth_map_between_strata
import Background.ideal_sheaf_tower_comap
import Background.ideal_sheaf_list_relation
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace blowup_boundary_convergence

theorem smooth_morphism_compatibility
    (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ i : ℕ, boundary_step_inductive_hypothesis P i (A i) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (dim_formula : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).dim ≤ T.dim)
    (h_apply_27 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion],
      ideal_sheaf_local_covering_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).base
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (H.comap q))
    (tale_covering_cond_5 : tale_covering_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion [H.comap q]) :
    stratification_lift q
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S₀ _ i => A i S₀)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) (H.comap q)).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S₀ _ i => A i S₀) S H).to_ideal_sheaf_data.toblowup_sequence := by
  have fiber_count_indexed : stratified_ideal_sheaf_list.boundary_pullback_count S q S.boundary.length
      = (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length := stratified_ideal_sheaf_list.boundary_pullback_count_full S q
  have h_smooth_map_2 := stratified_ideal_sheaf_list.smooth_map_between_strata P hmono A closed_ball_in_X hspec hshift h_nonzero_points_sum hinv T wronskian_vanishing_membership S q hV hO
    h_dim_eq_sd hV' dim_formula S.boundary.length le_rfl
  rw [fiber_count_indexed] at h_smooth_map_2
  have locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).proj
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).length ≫ S.stratum_inclusion) :=
    stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV _ _ le_rfl
  have h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).proj
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).length
        ≫ (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion) :=
    stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' _ _
      le_rfl
  have hF := boundary_resolution_invariance.boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A closed_ball_in_X hspec T wronskian_vanishing_membership S
    hV hO h_dim_eq_sd H tale_covering_cond_4 S.boundary.length le_rfl
  have hF' := boundary_resolution_invariance.boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A closed_ball_in_X hspec T wronskian_vanishing_membership
    (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' (boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback S q hV hO) dim_formula (H.comap q)
    tale_covering_cond_5 (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback S q hV hO
  have extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) locally_finite_type_9
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    h_nonzero_points_sum.blowup_dim_bounded hV _ locally_finite_type_9 _ _ h_dim_eq_sd
  have h_product_bound_4 : P (atlas_tower_lift_construction.extend_scheme_def S
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) locally_finite_type_9
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ extend_scheme_def_eq wronskian_vanishing_membership
  have tale_covering_hyp : tale_covering_condition
      ((boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).proj
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).length ≫ S.stratum_inclusion)
      ([divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).boundary
            (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length).length)) := by
    simpa [divisor_cover_construction.final_ideal_sheaf_data_unfold] using
      boundary_chain_vanishing_ideal_membership h_nonzero_points_sum S hV hO H (@hH hV.locally_finite_type_13)
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum S hV
    (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) locally_finite_type_9
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) H]
    S.boundary.length tale_covering_hyp
  have extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) h_locally_finite_type_8
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) (H.comap q)]
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim ≤ T.dim :=
    h_nonzero_points_sum.blowup_dim_bounded hV' _ h_locally_finite_type_8 _ _ dim_formula
  have h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) h_locally_finite_type_8
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) (H.comap q)]
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).dim := hmono _ _ extend_scheme wronskian_vanishing_membership
  have covering_condition_3 : tale_covering_condition
      ((boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).proj
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).length
        ≫ (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion)
      ([divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) (H.comap q)] ++
        List.drop (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length
          ((boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
            (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).boundary
            (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
              (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length).length)) := by
    simpa [divisor_cover_construction.final_ideal_sheaf_data_unfold] using
      boundary_chain_vanishing_ideal_membership h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV'
        (boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback S q hV hO) (H.comap q) (@h_apply_27 hV'.locally_finite_type_13)
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV'
    (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) h_locally_finite_type_8
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length) (H.comap q)]
    (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length covering_condition_3
  have hsep : stratification_ideal_multiplicity.boundary_separation_condition S
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length) S.boundary.length := hF.1
  have h_separation_bound : stratification_ideal_multiplicity.boundary_separation_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length)
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length := hF'.1
  simp only [atlas_tower_lift_construction.full_construction_eq]
  exact tower_comap_pullback.tower_comap_equality (P := P) (A := A) (closed_ball_in_X := closed_ball_in_X) (S := S) (q := q)
    (s := boundary_resolution_invariance.boundary_chain_at_index hinv T A S S.boundary.length)
    (s' := boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length)
    (approximation_admissibility := h_smooth_map_2) (locally_finite_type_9 := locally_finite_type_9) (h_locally_finite_type_8 := h_locally_finite_type_8) (hinv := hinv) (T := T) (h_nonzero_points_sum := h_nonzero_points_sum)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_comap_bound := h_comap_bound)
    (extend_scheme_def_eq := extend_scheme_def_eq) (h_product_bound_4 := h_product_bound_4) (hVU := hVU) (extend_scheme := extend_scheme) (h_extend_scheme_4 := h_extend_scheme_4) (hVU' := hVU')
    (hsep := hsep) (h_separation_bound := h_separation_bound)

theorem smooth_morphism_compatibility_general
    (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (h_resolution_2 : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution)
    (prop_stmt : _root_.ideal_sheaf_smooth_resolution.boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u})
    (h_boundary_prop_4 : _root_.ideal_sheaf_smooth_resolution.boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ i : ℕ, boundary_step_inductive_hypothesis P i (A i) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (T T' : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (p_dim : P T'.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (h_boundary_ne_top_2 : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (dim_formula : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).dim ≤ T'.dim)
    (h_apply_27 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion],
      ideal_sheaf_local_covering_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).base
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (H.comap q))
    (tale_covering_cond_5 : tale_covering_condition (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion [H.comap q]) :
    stratification_lift q
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T' (constant_family_selector A T')
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) (H.comap q)).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (constant_family_selector A T) S H).to_ideal_sheaf_data.toblowup_sequence := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [independent_of_ambient_dim_blowup_boundary_convergence_4 h_nonzero_points_sum hinv A T T' hle S hV h_dim_eq_sd H]
    exact smooth_morphism_compatibility h_nonzero_points_sum hinv P hmono A closed_ball_in_X hspec hshift T' p_dim S hV hO
      (le_trans h_dim_eq_sd hle) H hH tale_covering_cond_4 q hV' dim_formula h_apply_27 tale_covering_cond_5
  · rw [independent_of_ambient_dim_blowup_boundary_convergence_4 h_nonzero_points_sum hinv A T' T hle (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' dim_formula
      (H.comap q)]
    exact smooth_morphism_compatibility h_nonzero_points_sum hinv P hmono A closed_ball_in_X hspec hshift T wronskian_vanishing_membership S hV hO h_dim_eq_sd
      H hH tale_covering_cond_4 q hV' (le_trans dim_formula hle) h_apply_27 tale_covering_cond_5

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution

end
