import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.scheme_cech_nerve_base
import Background.diagram_morphism_tower
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.divisor_support_exists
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

namespace stratified_ideal_sheaf_list

theorem nonempty_smooth_map_between_strata
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ i : ℕ, boundary_step_inductive_hypothesis P i (A i) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (dim_formula : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution q
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).to_ideal_sheaf_data.toblowup_sequence
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).to_ideal_sheaf_data.toblowup_sequence) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have h_boundary_chain_zero : boundary_resolution_invariance.boundary_chain_at_index hinv T A S 0
        = ideal_sheaf_smooth_resolution.trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary :=
      atlas_tower_lift_construction.iterate_zero_eq hinv T (fun S₀ _ i => A i S₀) S
    have h_boundary_chain : boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.boundary_pullback_count S q 0)
        = ideal_sheaf_smooth_resolution.trivial_tower_data (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion
            (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult
            (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary := by
      rw [stratified_ideal_sheaf_list.boundary_pullback_count_zero]
      exact atlas_tower_lift_construction.iterate_zero_eq hinv T (fun S₀ _ i => A i S₀)
        (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
    rw [h_boundary_chain_zero, h_boundary_chain]
    simp only [ideal_sheaf_smooth_resolution.deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain]
    refine ⟨covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have h_mem_filter_10 : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType
        ((boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).proj
            (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).length ≫ S.stratum_inclusion) :=
      stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV _ _ le_rfl
    have h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
        ((boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
              (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).proj
            (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
              (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).length
          ≫ (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion) :=
      stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j) locally_finite_type_9 [] 0).dim ≤ T.dim :=
      h_nonzero_points_sum.blowup_dim_bounded (T := T) hV (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j) locally_finite_type_9 [] 0 h_dim_eq_sd
    have h_product_bound_4 :
        P (atlas_tower_lift_construction.extend_scheme_def S (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j) locally_finite_type_9 [] 0).dim :=
      hmono _ _ extend_scheme_def_eq wronskian_vanishing_membership
    have hVU := boundary_resolution_invariance.holds_boundary_resolution_invariance h_nonzero_points_sum S hV
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j) locally_finite_type_9
    have extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
            (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) h_locally_finite_type_8 [] 0).dim ≤ T.dim :=
      h_nonzero_points_sum.blowup_dim_bounded (T := T) hV'
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
        h_locally_finite_type_8 [] 0 dim_formula
    have h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
            (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) h_locally_finite_type_8 [] 0).dim :=
      hmono _ _ extend_scheme wronskian_vanishing_membership
    have hVU' := boundary_resolution_invariance.holds_boundary_resolution_invariance h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV'
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
      h_locally_finite_type_8
    have h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
        ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => boundary_resolution_invariance.ideal_multiplicity_preserved_under_smooth_pullback S q hV hO x
    have boundary_chain_succ : boundary_resolution_invariance.boundary_chain_at_index hinv T A S (j + 1)
        = divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) S
            (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j) [] 0 j :=
      atlas_tower_lift_construction.iterate_succ_eq hinv T (fun S₀ _ i => A i S₀) S j
    by_cases w_mem : (S.boundary[j]'h_mem_filter_10).comap q = ⊤
    · have boundary_count_stable : stratified_ideal_sheaf_list.boundary_pullback_count S q (j + 1) = stratified_ideal_sheaf_list.boundary_pullback_count S q j :=
        stratified_ideal_sheaf_list.boundary_pullback_count_trivial_comap S q j h_mem_filter_10 w_mem
      rw [boundary_chain_succ, boundary_count_stable]
      have h_stalk_index : j < ((boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).boundary
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).length).length :=
        lt_of_lt_of_le h_mem_filter_10
          (stratified_ideal_sheaf_list.ideal_sheaf_traversal_boundary_length_bound S (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j))
      have boundary_chain : (((boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).boundary
              (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).length).get ⟨j, h_stalk_index⟩).comap D.top_stratum_inclusion
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact stratified_ideal_sheaf_list.boundary_comap_top_preserved S q
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j)
          (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
            (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) D h_nonzero_points_sum hV hV' j h_mem_filter_10 w_mem
      exact divisor_existence_support.existence_of_divisor_under_conditions P A closed_ball_in_X j S q
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j)
        (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
        D locally_finite_type_9 h_nonzero_points_sum (hspec j) hV hm hO h_product_bound_4 hVU h_stalk_index boundary_chain hinv T extend_scheme_def_eq
    · have boundary_count_stable : boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
            (stratified_ideal_sheaf_list.boundary_pullback_count S q (j + 1))
          = divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
              (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
                (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) [] 0 (stratified_ideal_sheaf_list.boundary_pullback_count S q j) := by
        rw [stratified_ideal_sheaf_list.boundary_pullback_count_nontrivial_comap S q j h_mem_filter_10 w_mem]
        exact atlas_tower_lift_construction.iterate_succ_eq hinv T (fun S₀ _ i => A i S₀)
          (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) (stratified_ideal_sheaf_list.boundary_pullback_count S q j)
      rw [boundary_chain_succ, boundary_count_stable]
      exact ⟨stratification_lift_equality.blowup_family_existence (P := P) (A := A) (closed_ball_in_X := closed_ball_in_X) (j := j) (S := S)
        (q := q) (s := boundary_resolution_invariance.boundary_chain_at_index hinv T A S j)
        (s' := boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
          (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
        (approximation_admissibility := D) (locally_finite_type_9 := locally_finite_type_9) (h_locally_finite_type_8 := h_locally_finite_type_8) (hinv := hinv) (T := T)
        (h_nonzero_points_sum := h_nonzero_points_sum) (hspec := hspec j) (h_substitution_equiv_2 := hspec (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_comap_bound := h_comap_bound)
        (hj := h_mem_filter_10) (w_mem := w_mem) (h_product_bound_4 := h_product_bound_4) (hVU := hVU) (h_extend_scheme_4 := h_extend_scheme_4) (hVU' := hVU')
        (extend_scheme_def_eq := extend_scheme_def_eq) (extend_scheme := extend_scheme)⟩

def smooth_map_between_strata
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ i : ℕ, boundary_step_inductive_hypothesis P i (A i) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_dim_eq_sd : S.dim ≤ T.dim)
    (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (dim_formula : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    covering_data_ideal_sheaf_smooth_resolution q
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q)
        (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).to_ideal_sheaf_data.toblowup_sequence
      (boundary_resolution_invariance.boundary_chain_at_index hinv T A S j).to_ideal_sheaf_data.toblowup_sequence :=
  (nonempty_smooth_map_between_strata P hmono A closed_ball_in_X hspec hshift h_nonzero_points_sum hinv T wronskian_vanishing_membership S q hV hO h_dim_eq_sd hV' dim_formula
    j hj).some

end stratified_ideal_sheaf_list

end ideal_sheaf_smooth_resolution

end
