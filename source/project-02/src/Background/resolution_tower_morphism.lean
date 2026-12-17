import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.boundary_step_multiplicity
import Background.ideal_sheaf_comap_id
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

theorem resolution_tower_morphism_congruence
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : ideal_sheaf_boundary_tower.inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (h_degree_cond : ∀ (j : ℕ) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_sup_le_sup : torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.set_boundary L₁).good_hypotheses) (hV₂ : (T.set_boundary L₂).good_hypotheses) :
    morphism_respects_complexes (𝟙 T.scheme)
      (((build_resolution_data hres).borel_apply_strict L j₂ (T.set_boundary L₂)).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j₁ (T.set_boundary L₁)).toblowup_sequence) := by
  classical
  by_cases hcs : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.set_boundary L₁).scheme :=
      ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.set_boundary L₂).scheme :=
      ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower _ hV₂
    have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have j1_lt_boundary : j₁ < (T.set_boundary L₁).boundary.length := hj₁
    have boundary_index_lt : j₂ < (T.set_boundary L₂).boundary.length := hj₂
    have hpre : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary =
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ boundary_index_lt :=
      ideal_sheaf_boundary_tower.boundary_lookup_congruence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := h_degree_cond j₁ (T.set_boundary L₁) hV₁ j1_lt_boundary hdim hO h_intro_var2 hcs
    have hs₂ : _ ∨ _ := h_degree_cond j₂ (T.set_boundary L₂) hV₂ boundary_index_lt hdim hO h_intro_var2 hcs
    simp only [construction_compatibility]
    rcases hs₁ with ⟨finite_reindex_prop, combined_to_right_projection, case_hypothesis, he₁⟩ | ⟨finite_reindex_prop, hb₁, combined_to_right_projection, case_hypothesis, he₁⟩
    · rcases hs₂ with ⟨h_decay, h_projection, h_eq_13, he₂⟩ | ⟨h_decay, hb₂, h_projection, h_eq_13, he₂⟩
      · have reduce_polynomial_identity_to_S : morphism_respects_complexes (𝟙 T.scheme)
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₂) j₂ boundary_index_lt
              (ideal_sheaf_boundary_tower.ideal_comap_identity (T.set_boundary L₂))
              (ideal_sheaf_boundary_tower.boundary_comap_identity (T.set_boundary L₂))
              (L (ideal_sheaf_boundary_tower.boundary_step_default (T.set_boundary L₂) j₂ boundary_index_lt)) h_projection).to_sphereLike
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₁) j₁ j1_lt_boundary
              (ideal_sheaf_boundary_tower.ideal_comap_identity (T.set_boundary L₁))
              (ideal_sheaf_boundary_tower.boundary_comap_identity (T.set_boundary L₁))
              (L (ideal_sheaf_boundary_tower.boundary_step_default (T.set_boundary L₁) j₁ j1_lt_boundary)) combined_to_right_projection).to_sphereLike :=
          second_deriv_bound_2.h_morphism_compat T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((ideal_sheaf_boundary_tower.boundary_pullback_is_pullback hbc (T.set_boundary L₁) j₁ j1_lt_boundary
              (ideal_sheaf_boundary_tower.ideal_comap_identity (T.set_boundary L₁))
              (ideal_sheaf_boundary_tower.boundary_comap_identity (T.set_boundary L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ combined_to_right_projection h_projection
            (morphism_respects_complexes.of_ideal_sheaf_data
              (A := ideal_sheaf_boundary_tower.boundary_step_default (T.set_boundary L₂) j₂ boundary_index_lt)
              (B := ideal_sheaf_boundary_tower.boundary_step_default (T.set_boundary L₁) j₁ j1_lt_boundary) _ _ _
              (ideal_sheaf_boundary_tower.relation_preserved_trivial_boundary_case hres second_deriv_bound_2 n L O hL hbc h_approx_cond_2
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_sup_le_sup hV₁ hdim hO h_intro_var2 hcs hV₂ hdim hO h_intro_var2 hcs finite_reindex_prop))
        rw [he₁, he₂]
        simp only [scheme_tower.tow_eq_target]
        exact reduce_polynomial_identity_to_S
      · exact absurd (hpre.symm.trans finite_reindex_prop) h_decay
    · rcases hs₂ with ⟨h_decay, h_projection, h_eq_13, he₂⟩ | ⟨h_decay, hb₂, h_projection, h_eq_13, he₂⟩
      · exact absurd (hpre.trans h_decay) finite_reindex_prop
      · have hcomap : (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary).comap
            (𝟙 (T.set_boundary L₁).scheme) =
            ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary := by
          rw [Scheme.IdealSheafData.comap_id]
        have h_transform_inv_cancel : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ boundary_index_lt =
            (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary).comap
              (𝟙 (T.set_boundary L₁).scheme) := hpre.symm.trans hcomap.symm
        have h_log_house_bound_22 : normalized_blowup (𝟙 (T.set_boundary L₁).scheme)
            ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary).comap
              (𝟙 (T.set_boundary L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have reduce_polynomial_identity_to_S : morphism_respects_complexes (𝟙 T.scheme)
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₂) j₂ boundary_index_lt
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ boundary_index_lt)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₂) j₂ boundary_index_lt)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₂) j₂ boundary_index_lt)) h_projection).to_sphereLike
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₁) j₁ j1_lt_boundary
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ j1_lt_boundary)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₁) j₁ j1_lt_boundary)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₁) j₁ j1_lt_boundary)) combined_to_right_projection).to_sphereLike :=
          second_deriv_bound_2.h_morphism_compat T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((ideal_sheaf_boundary_tower.boundary_pullback_is_pullback hbc (T.set_boundary L₁) j₁ j1_lt_boundary
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ j1_lt_boundary)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₁) j₁ j1_lt_boundary) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ combined_to_right_projection h_projection
            (morphism_respects_complexes.of_ideal_sheaf_data
              (A := ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₂) j₂ boundary_index_lt)
              (B := ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₁) j₁ j1_lt_boundary) _ _ _
              (ideal_sheaf_boundary_tower.relation_preserved_nontrivial_boundary_case hres second_deriv_bound_2 n L O hL hbc h_approx_cond_2
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_sup_le_sup hV₁ hdim hO h_intro_var2 hcs hV₂ hdim hO h_intro_var2 hcs finite_reindex_prop))
        have hfin : morphism_respects_complexes (𝟙 T.scheme)
            (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ boundary_index_lt) hb₂
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₂) j₂
                boundary_index_lt (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ boundary_index_lt)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₂) j₂ boundary_index_lt)
                (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₂) j₂ boundary_index_lt)) h_projection)).to_sphereLike
            (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ j1_lt_boundary) hb₁
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₁) j₁
                j1_lt_boundary (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ j1_lt_boundary)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₁) j₁ j1_lt_boundary)
                (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₁) j₁ j1_lt_boundary)) combined_to_right_projection)).to_sphereLike := by
          rw [scheme_tower.ideal_sheaf_map_well_defined h_transform_inv_cancel hb₂ h_log_house_bound_22
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres noetherian_preservation_instance_exists (T.set_boundary L₂) j₂ boundary_index_lt
              (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ boundary_index_lt)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j (T.set_boundary L₂) j₂ boundary_index_lt)
              (L (ideal_sheaf_boundary_tower.boundary_step_with_provided_data (T.set_boundary L₂) j₂ boundary_index_lt)) h_projection)]
          exact morphism_respects_complexes.dia_extend reduce_polynomial_identity_to_S _ hb₁ h_log_house_bound_22
        rw [he₁, he₂]
        simp only [scheme_tower.tow_eq_target]
        exact hfin
  · have decomp_vanishing : ideal_sheaf_vanishing_set T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact morphism_respects_complexes.respects_complex_length_zero _ _ _
      (empty_ideal_set_gives_zero_length hres n L j₂ (T.set_boundary L₂) hV₂ hdim hO h_intro_var2
        hj₂ decomp_vanishing)
      (empty_ideal_set_gives_zero_length hres n L j₁ (T.set_boundary L₁) hV₁ hdim hO h_intro_var2
        hj₁ decomp_vanishing)

theorem resolution_main_inductive_step
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : ideal_sheaf_boundary_tower.inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (h_degree_cond : ∀ (j : ℕ) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj) :
    ideal_sheaf_boundary_tower.inductive_step_hypothesis_ideal_sheaf_boundary_tower hres n L :=
  ⟨fun T hV hdim hO h_intro_var2 L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_sup_le_sup hV₁ hV₂ =>
    resolution_tower_morphism_congruence hres second_deriv_bound_2 hbc h_approx_cond_2 n L O hL h_degree_cond T hV hdim hO h_intro_var2
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_sup_le_sup hV₁ hV₂⟩

theorem resolution_functorial_morphism
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : ideal_sheaf_boundary_tower.inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (h_degree_cond : ∀ (j : ℕ) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj) :
    concatenation_compatibility (fun d => d ≤ n) fun j => (build_resolution_data hres).borel_apply_strict L j :=
  ideal_sheaf_boundary_tower.dimension_bounded_induction_conclusion hres n L
    (resolution_main_inductive_step hres second_deriv_bound_2 hbc h_approx_cond_2 n L O hL h_degree_cond)

end ideal_sheaf_smooth_resolution

end
