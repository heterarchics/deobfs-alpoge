import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.going_down_krull_dim
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

structure inductive_hypothesis_for_resolution : Prop where
  resolution_hypothesis_3 :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      locally_generated_by_chart p Z E → normalized_blowup π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, ideal_sheaf_order A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ ideal_sheaf_vanishing_set A μ →
        ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, ideal_sheaf_local_covering_condition k p A μ H →
          ideal_sheaf_local_covering_condition k (π ≫ p) A₁ μ (ideal_sheaf_data_ker_of_morphism π Z H)
  resolution_hypothesis :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), normalized_blowup π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set A μ →
        ideal_sheaf_vanishing_set A₁ μ ⊆ (⇑π.base) ⁻¹' ideal_sheaf_vanishing_set A μ
  resolution_hypothesis_5 :
    ∀ T : torsion_data.{u}, T.good_hypotheses → ∀ (s : T.tower_data_type) (i : ℕ), i ≤ s.toblowup_sequence.length →
      scheme_dim (s.toblowup_sequence.blowup_sequence_term i) ≤ T.dim
  ih_for_resolution :
    ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses),
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : divisor_cover_construction.finite_open_cover_data T,
        divisor_cover_construction.valid_dichotomy_cover T D frame_derivative_formula.locally_finite_type_13
          (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T)
  ih_resolution :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      tale_covering_condition p (H :: N) → locally_generated_by_chart p Z N → H ≤ Z →
      locally_generated_by_chart p Z (H :: N)
  resolution_hypothesis_2 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (s : T.tower_data_type) (i : ℕ), i ≤ s.toblowup_sequence.length →
      (T.step_three s i).good_hypotheses
  multiplicity_bound_chain :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.tower_data_type) (i : ℕ), i ≤ s.toblowup_sequence.length →
        ∀ x : ↥(s.toblowup_sequence.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (T.mult : ℕ∞)
  restricted_scheme_dim_le_total :
    ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses),
      scheme_dim (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).scheme ≤ T.dim
  h_inductive_hypothesis :
    ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses),
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
        (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T) →
      (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).good_hypotheses
  resolution_hypothesis_4 :
    ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses),
      divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
        (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion],
        ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).base
          (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
          (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).ideal (atlas_tower_lift_construction.multiplicity_index T)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula)
  resolution_hypothesis_6 :
    ∀ (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses),
      divisor_cover_construction.valid_dichotomy_cover T (atlas_tower_lift_construction.construct_derivative_bound T frame_derivative_formula) frame_derivative_formula.locally_finite_type_13
        (atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula) (atlas_tower_lift_construction.multiplicity_index T) →
      tale_covering_condition (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion
        [atlas_tower_lift_construction.atlas_ideal_sheaf_data T frame_derivative_formula]
  resolution_hypothesis_7 : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}

theorem inductive_hypothesis_for_resolution.boundary_objects_dim_bounded (hf : inductive_hypothesis_for_resolution.{u}) {S : torsion_data.{u}} (frame_derivative_formula : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    scheme_dim (s.obj i) ≤ S.dim :=
  hf.resolution_hypothesis_5 S frame_derivative_formula s.to_ideal_sheaf_data i (by simpa using hi)

theorem inductive_hypothesis_for_resolution.blowup_dim_bounded (hf : inductive_hypothesis_for_resolution.{u}) {T S : torsion_data.{u}} (frame_derivative_formula : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.boundary_objects_dim_bounded frame_derivative_formula s s.length le_rfl) hdim

private theorem smooth_structure_respects_morphism_equality {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : ideal_sheaf_local_covering_condition k p A m H) :
    ideal_sheaf_local_covering_condition k q A m H := by
  subst h
  exact hH

theorem inductive_hypothesis_for_resolution.smoothness_transfers_along_tower (hf : inductive_hypothesis_for_resolution.{u}) {T : torsion_data.{u}}
    (frame_derivative_formula : T.good_hypotheses) (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.tower_data_type) (i : ℕ) (hi : i < s.toblowup_sequence.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.composed_projection i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.composed_projection (i + 1))]
    (H : (s.toblowup_sequence.blowup_sequence_term i).IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition T.base (s.composed_projection i) (s.ideal i) T.mult H) :
    ideal_sheaf_local_covering_condition T.base (s.composed_projection (i + 1)) (s.ideal (i + 1)) T.mult
      (ideal_sheaf_data_ker_of_morphism (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i) H) := by
  have hi' : i ≤ s.toblowup_sequence.length := le_of_lt hi
  have tendsto_v := hf.resolution_hypothesis_2 T frame_derivative_formula s i hi'
  have h_component_weight_2 := hf.resolution_hypothesis_2 T frame_derivative_formula s (i + 1) hi
  have : CharZero T.base := frame_derivative_formula.charZero
  have : AlgebraicGeometry.Smooth (s.composed_projection i) := tendsto_v.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term (i + 1)) := h_component_weight_2.noetherian_scheme_from_condition
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toblowup_sequence.blowup_sequence_term (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toblowup_sequence.blowup_sequence_step i ≫ s.composed_projection i) := by
    rw [← tower_with_ideal_data.strat_morphism_succ_recurrence]
    infer_instance
  have h_regular_embedding_2 : locally_generated_by_chart (s.composed_projection i) (s.toblowup_sequence.center i) (s.boundary i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_satisfies_condition i hi
  have key := hf.resolution_hypothesis_3 T.base (s.composed_projection i)
    (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i) (s.boundary i) h_regular_embedding_2
    (s.toblowup_sequence.cosimplicial_object_succ_center_commutative i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    frame_derivative_formula.one_le_mult (hf.multiplicity_bound_chain T frame_derivative_formula add_order_eq_n s i hi') (s.h_tower_cond i hi)
    (s.tower_index_bound i hi) H hH
  exact smooth_structure_respects_morphism_equality (tower_with_ideal_data.strat_morphism_succ_recurrence s i).symm key

theorem inductive_hypothesis_for_resolution.smoothness_preserved_extending_list (hf : inductive_hypothesis_for_resolution.{u}) {T : torsion_data.{u}}
    (s : T.tower_data_type) (i : ℕ) (hi : i < s.toblowup_sequence.length)
    [AlgebraicGeometry.Smooth (s.composed_projection i)]
    (H : (s.toblowup_sequence.blowup_sequence_term i).IdealSheafData)
    (N : List (s.toblowup_sequence.blowup_sequence_term i).IdealSheafData)
    (h_regular_embedding_2 : tale_covering_condition (s.composed_projection i) (H :: N))
    (threshold_bound_3 : locally_generated_by_chart (s.composed_projection i) (s.toblowup_sequence.center i) N)
    (h_intro_var_35 : H ≤ s.toblowup_sequence.center i) :
    locally_generated_by_chart (s.composed_projection i) (s.toblowup_sequence.center i) (H :: N) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth
      ((s.toblowup_sequence.center i).subschemeι ≫ s.composed_projection i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_smooth_morphism i hi
  exact hf.ih_resolution T.base (s.composed_projection i) (s.toblowup_sequence.center i) H N aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2 threshold_bound_3 h_intro_var_35

theorem vanishing_ideal_le_support_containment {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (morphism_evaluation_at_points : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    vanishing_ideal_eq_self_smooth_charzero p Z morphism_evaluation_at_points
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have alg_elem_in_bot_over_alg_closed := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := alg_elem_in_bot_over_alg_closed.mp hle
  rw [hZ'] at h2
  exact h2

theorem inductive_hypothesis_for_resolution.ideal_sheaf_le_center_of_support_subset (hf : inductive_hypothesis_for_resolution.{u}) {T : torsion_data.{u}}
    (frame_derivative_formula : T.good_hypotheses) (s : T.tower_data_type) (i : ℕ) (hi : i < s.toblowup_sequence.length)
    (J : (s.toblowup_sequence.blowup_sequence_term i).IdealSheafData)
    (hsupp : ((s.toblowup_sequence.center i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i))
      ⊆ (J.support : Set ↥(s.toblowup_sequence.blowup_sequence_term i))) :
    J ≤ s.toblowup_sequence.center i := by
  have : CharZero T.base := frame_derivative_formula.charZero
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.composed_projection i) :=
    (hf.resolution_hypothesis_2 T frame_derivative_formula s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toblowup_sequence.center i).subschemeι ≫ s.composed_projection i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_smooth_morphism i hi
  exact vanishing_ideal_le_support_containment (s.composed_projection i) (s.toblowup_sequence.center i) J hc hsupp

theorem inductive_hypothesis_for_resolution.state_satisfies_property (hf : inductive_hypothesis_for_resolution.{u}) {T : torsion_data.{u}}
    (frame_derivative_formula : T.good_hypotheses) (s : T.tower_data_type) : maximality_condition_ideal_sheaf_smooth_resolution s := by
  intro i hi
  exact fun J hsupp => hf.ideal_sheaf_le_center_of_support_subset frame_derivative_formula s i hi J hsupp

theorem inductive_hypothesis_for_resolution.boundary_component_satisfies_property (hf : inductive_hypothesis_for_resolution.{u}) {S : torsion_data.{u}}
    (frame_derivative_formula : S.good_hypotheses) (u : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) :
    maximality_condition_ideal_sheaf_smooth_resolution u.to_ideal_sheaf_data :=
  hf.state_satisfies_property frame_derivative_formula u.to_ideal_sheaf_data

end ideal_sheaf_smooth_resolution
