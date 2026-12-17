import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.ideal_sheaf_operations
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_subscheme
import Background.smooth_subscheme_covering
import Background.ideal_data_subscheme
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_filter_shift
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.diagram_sequence_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem boundary_subscheme_noetherian_ideal_sheaf_boundary_tower (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.noetherian_scheme_from_condition
  have h_next_component := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact h_next_component.toIsEmbedding.toIsInducing.noetherianSpace

abbrev boundary_support_set_ideal_sheaf_smooth_resolution (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult}

theorem boundary_support_set_is_closed (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (boundary_support_set_ideal_sheaf_smooth_resolution T j hj) := by
  have := boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T hV j hj
  exact TopologicalSpace.NoetherianSpace.set_of_contained_in_closed_is_closed
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult)

theorem boundary_component_eq_open_support (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
      ideal_data_of_open_subscheme (T.boundary.get ⟨j, hj⟩) ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩ :=
  ideal_sheaf_boundary_tower.boundary_ideal_sheaf_open_case T j hj h

theorem boundary_component_eq_top_when_not_open (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ :=
  ideal_sheaf_boundary_tower.boundary_ideal_sheaf_not_open_case T j hj h

theorem boundary_satisfies_predicate (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_smooth_over_field T.stratum_inclusion (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((tale_covering_condition_iff T.stratum_inclusion T.boundary).1 hV.tale_covering_3).1 _ hmem

theorem boundary_component_support_subset_mult_locus (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult := by
  by_cases h : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (((⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := boundary_support_set_is_closed T hV j hj
    rw [boundary_component_eq_open_support T j hj h,
      support_of_ideal_data_open (T.boundary.get ⟨j, hj⟩) ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [boundary_component_eq_top_when_not_open T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [mem_support_iff_stalk_ne_top] at hx'
    exact absurd (stalk_ideal_top_is_top x) hx'

theorem boundary_divisor_smooth_composition (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι ≫ T.stratum_inclusion) := by
  have smooth_alg : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  by_cases h : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)
  · have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
      ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (T.boundary.get ⟨j, hj⟩)).1
        (boundary_satisfies_predicate T hV j hj)).2
    rw [boundary_component_eq_open_support T j hj h]
    exact smooth_preserved_by_ideal_data_open (T.boundary.get ⟨j, hj⟩)
      ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩ (boundary_support_set_is_closed T hV j hj) T.stratum_inclusion
  · rw [boundary_component_eq_top_when_not_open T j hj h]
    exact ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (⊤ : T.scheme.IdealSheafData)).1
      (smooth_top_satisfies_property T.stratum_inclusion)).2

theorem boundary_divisor_local_chart_existence (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data T.stratum_inclusion U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        ideal_sheaf_data_restrict (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        ideal_sheaf_data_restrict (T.boundary.get ⟨i, hi⟩) U = c.pullback_ideal {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      ideal_sheaf_data_restrict (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) U = c.pullback_ideal {b} := by
  classical
  by_cases hopen : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)
  · have h_is_closed_6 : IsClosed (boundary_support_set_ideal_sheaf_smooth_resolution T j hj) := boundary_support_set_is_closed T hV j hj
    have hpre : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
        ideal_data_of_open_subscheme (T.boundary.get ⟨j, hj⟩)
          (⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      boundary_component_eq_open_support T j hj hopen
    have h1 : x ∈ ((ideal_data_of_open_subscheme (T.boundary.get ⟨j, hj⟩)
        (⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [support_of_ideal_data_open (T.boundary.get ⟨j, hj⟩)
      (⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) h_is_closed_6] at h1
    obtain ⟨U₀, h_neighborhood_2, hU₀⟩ := exists_open_containing_point_in_closed_image (T.boundary.get ⟨j, hj⟩)
      (⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, h_gaussian_emb, n, c, a, hinj, hnone, hsome⟩ :=
      (((tale_covering_condition_iff T.stratum_inclusion T.boundary).1 hV.tale_covering_3).2 x).elim_2
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨h_neighborhood_2, h_gaussian_emb⟩
    have subscheme_preimage_bound : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have ideal_sheaf_data_prop : ideal_sheaf_data_restrict (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (U₀ ⊓ U₁) =
        ideal_sheaf_data_restrict (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact ideal_data_open_preimage_eq _ _ h_is_closed_6 _ subscheme_preimage_bound
    have h_ne_none : a j ≠ none := by
      intro haj
      have h2 : ideal_sheaf_data_restrict (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : ideal_sheaf_data_restrict (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [ideal_sheaf_data_prop]
        exact section_top_restriction_top _ hUle h2
      exact vanishing_locus_complement _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) h_ne_none
    refine ⟨U₀ ⊓ U₁, hxU, n, c.restrict_embedding_to_smaller_subalgebra hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine section_top_restriction_top _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine section_restriction_compat hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [ideal_sheaf_data_prop]
      refine section_restriction_compat hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [boundary_component_eq_top_when_not_open T j hj hopen] at hx
    exact (mem_support_iff_stalk_ne_top (⊤ : T.scheme.IdealSheafData) x).1 hx
      (stalk_ideal_top_is_top x)

theorem boundary_divisor_locally_principal (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    locally_principal_ideal (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) := by
  have smooth_alg : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  by_cases h : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj)
  · rw [boundary_component_eq_open_support T j hj h]
    exact closed_subscheme_preserves_locally_principal (T.boundary.get ⟨j, hj⟩)
      ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, h⟩ (boundary_support_set_is_closed T hV j hj)
      (((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (T.boundary.get ⟨j, hj⟩)).1
        (boundary_satisfies_predicate T hV j hj)).1)
  · rw [boundary_component_eq_top_when_not_open T j hj h]
    exact ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (⊤ : T.scheme.IdealSheafData)).1
      (smooth_top_satisfies_property T.stratum_inclusion)).1

theorem boundary_divisor_property_ideal_sheaf_smooth_resolution_2 (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary := by
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, morphism_evaluation_at_points⟩ :=
    boundary_divisor_local_chart_existence T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, morphism_evaluation_at_points⟩
  · intro i hi i' hi' t hti h_inv_bound_2
    exact hinj i i' hi hi' t hti h_inv_bound_2
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem boundary_divisor_property_ideal_sheaf_smooth_resolution_3 (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) :=
  identity_admissible_for_valid_ideal _ (boundary_divisor_locally_principal T hV j hj)

theorem boundary_divisor_ideal_factorization (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal := by
  have := hV.noetherian_scheme_from_condition
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have hle : T.ideal ≤ ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult :=
    smooth_ideal_power_from_list T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.ideal T.boundary
      (boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj) T.mult (boundary_component_support_subset_mult_locus T hV j hj)
  exact locally_principal_ideal.exists_nonzero_poly_representing
    ((boundary_divisor_locally_principal T hV j hj).pow T.mult) hle

theorem boundary_divisor_support_in_vanishing_locus :
    ∀ (T : torsion_data.{u}) (_ : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length),
      (((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) ⊆
        ideal_sheaf_vanishing_set T.ideal T.mult :=
  fun T hV j hj => boundary_component_support_subset_mult_locus T hV j hj

theorem boundary_divisor_universal_ideal_sheaf_smooth_resolution_2 :
    ∀ (T : torsion_data.{u}) (_ : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length),
      normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) :=
  fun T hV j hj => boundary_divisor_property_ideal_sheaf_smooth_resolution_3 T hV j hj

theorem boundary_divisor_smooth_universal :
    ∀ (T : torsion_data.{u}) (_ : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι ≫ T.stratum_inclusion) :=
  fun T hV j hj => boundary_divisor_smooth_composition T hV j hj

theorem boundary_divisor_universal_ideal_sheaf_smooth_resolution_3 :
    ∀ (T : torsion_data.{u}) (_ : T.good_hypotheses) (j : ℕ) (hj : j < T.boundary.length),
      locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary :=
  fun T hV j hj => boundary_divisor_property_ideal_sheaf_smooth_resolution_2 T hV j hj

theorem boundary_divisor_ideal_factorization_bounded :
    ∀ (T : torsion_data.{u}) (_ : T.good_hypotheses)
      (_ : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => boundary_divisor_ideal_factorization T hV j hj

end ideal_sheaf_smooth_resolution

end
