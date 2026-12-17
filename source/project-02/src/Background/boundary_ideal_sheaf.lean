import Mathlib
import Background.ideal_data_subscheme
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_vanishing
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.boundary_divisor_smooth
import Background.diagram_sequence_construction
import Background.ideal_sheaf_evaluation
import Background.krull_dim_subscheme
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.boundary_subscheme_smooth
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.smooth_disjoint_components
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem ideal_multiplicity_bound_at_diagram_points (T : torsion_data.{u}) (psi_maps_into_b : T.multiplicity_bound_torsion_data_pullback_tower) (x : ↥T.scheme) :
    ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) := psi_maps_into_b x

private theorem ideal_multiplicity_relation (T : torsion_data.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion) (h_intro_var2 : T.finite_type_multiplicity_condition h) :
    ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult := h_intro_var2

private theorem comap_support_image {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem boundary_components_disjoint_ideal_sheaf_boundary_tower_2 (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.locally_finite_type_13
  have := hV.smooth
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_satisfies_predicate T hV j hj)).2
  have h := smooth_implies_disjoint_components_proof
  unfold smooth_implies_disjoint_components at h
  exact h T.base _ _ aeval_homogeneous_scaling_span_integrality_transcendence

private theorem boundary_ideal_factorization (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj = T.ideal := by
  have hex : ∃ B, ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * B = T.ideal :=
    boundary_divisor_ideal_factorization T hV j hj
  have h := ideal_quotient_by_power_spec T.ideal (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult hex
  simpa [ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j, comap_identity_is_identity,
    Scheme.IdealSheafData.comap_id] using h

theorem comap_boundary_property (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (psi_maps_into_b : T.multiplicity_bound_torsion_data_pullback_tower) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (j : ℕ)
    (hj : j < T.boundary.length) :
    gen_generic_preservation
      ((ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.locally_finite_type_13
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T hV j hj
  have h_log_factorial_bound : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult *
      ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj = T.ideal := boundary_ideal_factorization T hV j hj
  have horder : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x =
      (T.mult : ℕ∞) * ideal_sheaf_order (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) x +
        ideal_sheaf_order (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) x := by
    intro x
    rw [← h_log_factorial_bound, order_function_additive T.base T.stratum_inclusion, order_function_power T.base T.stratum_inclusion]
  rw [ideal_sheaf_avoids_irreducible_components_iff]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases p_j_eq_two_false : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ ideal_sheaf_vanishing_set T.ideal T.mult
  · have hsep := boundary_components_disjoint_ideal_sheaf_boundary_tower_2 T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      connected_component_subset_irreducible_component hsep hC hx
    have h_in_support_4 : x ∈ boundary_support_set_ideal_sheaf_smooth_resolution T j hj := by
      intro z hz
      exact p_j_eq_two_false z (hcc hz)
    have hopen : IsOpen (boundary_support_set_ideal_sheaf_smooth_resolution T j hj) := boundary_connected_component_open T hV j hj
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (boundary_support_set_ideal_sheaf_smooth_resolution T j hj) := boundary_support_set_is_closed T hV j hj
    have h_subscheme_mem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support := by
      rw [boundary_component_eq_open_support T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((ideal_data_of_open_subscheme (T.boundary.get ⟨j, hj⟩)
            ⟨boundary_support_set_ideal_sheaf_smooth_resolution T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [support_of_ideal_data_open _ _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
        exact ⟨x, h_in_support_4, rfl⟩
      exact hmem
    have in_ideal_support : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj).support :=
      comap_support_image _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (multiplicity_pos_iff_support _ _).mpr in_ideal_support
    have h2 : (1 : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (multiplicity_pos_iff_support _ _).mpr h_subscheme_mem
    have h3 : (T.mult : ℕ∞) + 1 ≤ ideal_sheaf_order T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * ideal_sheaf_order (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            ideal_sheaf_order (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = ideal_sheaf_order T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : ideal_sheaf_order T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      ideal_multiplicity_bound_at_diagram_points T psi_maps_into_b _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have reduction_coordinate_height_dichotomy : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at p_j_eq_two_false
    obtain ⟨y, h_c_exists_3, hy⟩ := p_j_eq_two_false
    have hy0 : ideal_sheaf_order T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases valued_at_least_m_or_zero T.base T.stratum_inclusion T.ideal T.mult
        (ideal_multiplicity_relation T hV.locally_finite_type_13 h_intro_var2)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((ideal_sheaf_vanishing_set_mem T.ideal T.mult _).mpr h) hy
    have hle : ideal_sheaf_order (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have j_squared_eq_neg_one : ideal_sheaf_order (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj).support :=
      comap_support_image _ _ (hsub h_c_exists_3)
    rw [← multiplicity_pos_iff_support, j_squared_eq_neg_one] at hmem
    simp at hmem

theorem boundary_stratum_validity (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (psi_maps_into_b : T.multiplicity_bound_torsion_data_pullback_tower) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (j : ℕ)
    (hj : j < T.boundary.length) (ideal_ne_top : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤) :
    (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses := by
  have := hV.charZero
  have := hV.locally_finite_type_13
  have := hV.quasi_compact_hyp
  have := hV.smooth
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    ((ideal_sheaf_smooth_over_field_iff T.stratum_inclusion (T.boundary.get ⟨j, hj⟩)).mp
      (boundary_satisfies_predicate T hV j hj)).2
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have h_intro_135 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) := inferInstance
  exact
    { charZero := hV.charZero
      locally_finite_type_13 := h_intro_135
      generic_preservation_2 := comap_boundary_property T hV psi_maps_into_b h_intro_var2 j hj
      one_le_mult := hV.one_le_mult
      quasi_compact_hyp := hqc
      smooth := aeval_homogeneous_scaling_span_integrality_transcendence
      tale_covering_3 := ideal_sheaf_eval_boundary.comap_erase_idx_eq_comap_erase T hV j hj }

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
