import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.scheme_presheaf_morphism
import Background.ideal_sheaf_localization_4
import Background.etale_presheaf_compat
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_scheme_hom
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

variable (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).tower_data_type)

def chart_scheme (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) :
    (t : ℕ) → (s.toblowup_sequence.blowup_sequence_term t).Opens
  | 0 => U₀
  | t + 1 => s.toblowup_sequence.blowup_sequence_step t ⁻¹ᵁ chart_scheme U₀ t

@[simp]
theorem iterated_open_base_case (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) :
    chart_scheme T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem iterated_open_succ_step (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    chart_scheme T j hj I₀ E₀ s U₀ (t + 1) =
      s.toblowup_sequence.blowup_sequence_step t ⁻¹ᵁ chart_scheme T j hj I₀ E₀ s U₀ t := rfl

def iterated_open_transition_morphism (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    (↑(chart_scheme T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(chart_scheme T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toblowup_sequence.blowup_sequence_step t ∣_ chart_scheme T j hj I₀ E₀ s U₀ t

theorem iterated_open_morphism_commutes (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t ≫ (chart_scheme T j hj I₀ E₀ s U₀ t).ι =
      (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toblowup_sequence.blowup_sequence_step t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toblowup_sequence.blowup_sequence_step t)
    (chart_scheme T j hj I₀ E₀ s U₀ t)

theorem iterated_open_preserves_closed (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))) (t : ℕ) :
    IsClosed ((chart_scheme T j hj I₀ E₀ s U₀ t : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((chart_scheme T j hj I₀ E₀ s U₀ n : Set ↥(s.toblowup_sequence.blowup_sequence_term n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toblowup_sequence.blowup_sequence_step n ⁻¹ᵁ
              (⟨(chart_scheme T j hj I₀ E₀ s U₀ n : Set ↥(s.toblowup_sequence.blowup_sequence_term n))ᶜ, hV⟩ :
                (s.toblowup_sequence.blowup_sequence_term n).Opens)) : (s.toblowup_sequence.blowup_sequence_term (n + 1)).Opens) :
            Set ↥(s.toblowup_sequence.blowup_sequence_term (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have base_result_concludes_main_package : IsOpen ((chart_scheme T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toblowup_sequence.blowup_sequence_term (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp base_result_concludes_main_package

theorem iterated_open_smooth_morphism (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (t : ℕ) (ht : t ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.Smooth ((chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ s.composed_projection t) := by
  have : AlgebraicGeometry.Smooth (s.composed_projection t) :=
    tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hV s t ht
  infer_instance

theorem center_support_subset_mult (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (_hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (t : ℕ) (ht : t < s.toblowup_sequence.length) :
    (((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      ideal_sheaf_vanishing_set ((s.ideal t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (chart_scheme T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toblowup_sequence.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (chart_scheme T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toblowup_sequence.center t).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t)) := hy1
  have hc : (chart_scheme T j hj I₀ E₀ s U₀ t).ι.base y ∈ ideal_sheaf_vanishing_set (s.ideal t) T.mult :=
    s.h_tower_cond t ht hy2
  have add_order_eq_n : (T.mult : ℕ∞) ≤
      ideal_sheaf_order (s.ideal t) ((chart_scheme T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (ideal_sheaf_vanishing_set_mem _ _ _).1 hc
  refine (ideal_sheaf_vanishing_set_mem _ _ _).2 ?_
  rw [ideal_sheaf_comap_open_immersion]
  exact add_order_eq_n

theorem boundary_condition_preserved_under_pullback (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (t : ℕ) (ht : t < s.toblowup_sequence.length) :
    locally_generated_by_chart ((chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ s.composed_projection t)
      ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.composed_projection t) :=
    tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hV s t (le_of_lt ht)
  have h_pow_le_e : locally_generated_by_chart (s.composed_projection t) (s.toblowup_sequence.center t) (s.boundary t) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_satisfies_condition t ht
  exact smooth_pullback_membership_relation (s.composed_projection t) (chart_scheme T j hj I₀ E₀ s U₀ t).ι
    (s.toblowup_sequence.center t) (s.boundary t) h_pow_le_e

theorem boundary_succ_recursion (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (t : ℕ) (ht : t < s.toblowup_sequence.length) :
    List.map (fun D => D.comap (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (ideal_sheaf_data_ker_of_morphism (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t)
            ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [ideal_sheaf_data_comap (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t)
            ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term (t + 1)) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toblowup_sequence.blowup_sequence_term (t + 1)) := inferInstance
  have hex : (ideal_sheaf_data_comap (s.toblowup_sequence.blowup_sequence_step t) (s.toblowup_sequence.center t)).comap
        (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι =
      ideal_sheaf_data_comap (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t)
        ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) :=
    comap_domain_singleton (s.toblowup_sequence.blowup_sequence_step t) (s.toblowup_sequence.center t)
      (chart_scheme T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toblowup_sequence.blowup_sequence_term t).IdealSheafData,
      (ideal_sheaf_data_ker_of_morphism (s.toblowup_sequence.blowup_sequence_step t) (s.toblowup_sequence.center t) D).comap
          (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι =
        ideal_sheaf_data_ker_of_morphism (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t)
          ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    ideal_sheaf_data_restrict_commute (s.toblowup_sequence.blowup_sequence_step t) (s.toblowup_sequence.center t) D
      (chart_scheme T j hj I₀ E₀ s U₀ t)
  rw [s.h_tower t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section section_name_8

variable (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})

def lifted_closed_morphism [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    (↑(chart_scheme T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t :=
  (chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t

theorem lifted_closed_morphism_unfold [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t =
      (chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t := rfl

theorem lifted_closed_morphism_is_closed_immersion [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (chart_scheme T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_open_is_closed_immersion (chart_scheme T j hj I₀ E₀ s U₀ t)
      (iterated_open_preserves_closed T j hj I₀ E₀ s U₀ hU t)
  have h_next_component : AlgebraicGeometry.IsClosedImmersion (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) :=
    boundary_morphism_is_closed_immersion hres hno T j hj I₀ E₀ s hpr t
  rw [lifted_closed_morphism_unfold]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι h_next_component

theorem lifted_morphism_compat_map [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t =
      iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t ≫ lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t
  have h2 := iterated_open_morphism_commutes T j hj I₀ E₀ s U₀ t
  have e1 : lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t =
      (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [lifted_closed_morphism_unfold]
    exact Category.assoc _ _ _
  have e2 : (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) =
      (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toblowup_sequence.blowup_sequence_step t ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have eval_rename_sum_inr_eq_aeval_map : (chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toblowup_sequence.blowup_sequence_step t ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) =
      ((chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toblowup_sequence.blowup_sequence_step t) ≫
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have bounded_rational_projection_from_linear_map : ((chart_scheme T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toblowup_sequence.blowup_sequence_step t) ≫
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t =
      (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t ≫ (chart_scheme T j hj I₀ E₀ s U₀ t).ι) ≫
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have bounded_height_and_index_main_implication : (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t ≫ (chart_scheme T j hj I₀ E₀ s U₀ t).ι) ≫
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t =
      iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t ≫ lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [lifted_closed_morphism_unfold]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (eval_rename_sum_inr_eq_aeval_map.trans (bounded_rational_projection_from_linear_map.trans bounded_height_and_index_main_implication)))

theorem lifted_morphism_factors_through_structure [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (t : ℕ) :
    lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t =
      (chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ s.composed_projection t := by
  have h1 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toblowup_sequence.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ :=
    proj_compatibility_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toblowup_sequence.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) ≫ T.stratum_inclusion = s.composed_projection t :=
    (Category.assoc (s.toblowup_sequence.stratum_inclusion t) (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) T.stratum_inclusion).trans
      (tower_with_ideal_data.composed_projection_unfold s t).symm
  have h3 : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.stratum_inclusion = s.composed_projection t := by
    rw [h1]
    exact h2
  have key : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
      truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t = s.composed_projection t :=
    (Category.assoc (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) T.stratum_inclusion).symm.trans h3
  have e1 : lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t =
      (chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) := by
    rw [lifted_closed_morphism_unfold]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (chart_scheme T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem lifted_morphism_kernel_recursion [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))) (t : ℕ)
    (ht : t < s.toblowup_sequence.length) :
    Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length = s.toblowup_sequence.length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.tower_of_transform_eq_original, scheme_tower.to_diagram_length]
  have t_lt_length : t < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length := by
    rw [hlen]; exact ht
  have h_div_le_self_2 : t + 1 ≤ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.length := t_lt_length
  have : AlgebraicGeometry.IsNoetherian
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    lifted_filtration_noetherian (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr (t + 1) h_div_le_self_2
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) :=
    lifted_filtration_kernel_formula (T.boundary.get ⟨j, hj⟩).subschemeι
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t t_lt_length
  have h := closed_immersion_square_ker_global
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toblowup_sequence.blowup_sequence_step t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      (tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (chart_scheme T j hj I₀ E₀ s U₀ t) (iterated_open_preserves_closed T j hj I₀ E₀ s U₀ hU t) existence_of_differentiable_determinant_function
  rw [lifted_closed_morphism_unfold, lifted_closed_morphism_unfold, iterated_open_succ_step]
  exact h

private theorem ideal_support_contained_in_iterated_open (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) :
    ∀ t : ℕ, t ≤ s.toblowup_sequence.length →
      (((s.ideal t).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) ⊆
        ((chart_scheme T j hj I₀ E₀ s U₀ t : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toblowup_sequence.length := hn
      have h1 := s.tower_ideal_support_preimage n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toblowup_sequence.blowup_sequence_step n).base x ∈
          (((s.ideal n).support : Set ↥(s.toblowup_sequence.blowup_sequence_term n))) := h1 hx
      exact h2 hx1

private theorem center_support_subset_of_open_cover (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (t : ℕ) (ht : t < s.toblowup_sequence.length) :
    (((s.toblowup_sequence.center t).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) ⊆
      ((chart_scheme T j hj I₀ E₀ s U₀ t : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := by
  intro x hx
  have h1 : x ∈ ideal_sheaf_vanishing_set (s.ideal t) T.mult := s.h_tower_cond t ht hx
  have h2 : x ∈ ideal_sheaf_vanishing_set (s.ideal t) 1 :=
    ideal_sheaf_vanishing_antitone (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (ideal_sheaf_vanishing_one_iff_support _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) := h3
  exact ideal_support_contained_in_iterated_open T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem ideal_sheaf_data_comap_trans {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (left_kernel_of_one_minus_eps : pushforward_ideal ι J = Z) :
    pushforward_ideal (ι ≫ emb) J = pushforward_ideal emb Z := by
  subst left_kernel_of_one_minus_eps
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem center_eq_comap_of_support [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (t : ℕ) (ht : t < s.toblowup_sequence.length) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t =
      pushforward_ideal (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι) := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed ((chart_scheme T j hj I₀ E₀ s U₀ t : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) :=
    iterated_open_preserves_closed T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (chart_scheme T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_open_is_closed_immersion _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hsub : (((s.toblowup_sequence.center t).support : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) ⊆
      ((chart_scheme T j hj I₀ E₀ s U₀ t : Set ↥(s.toblowup_sequence.blowup_sequence_term t))) :=
    center_support_subset_of_open_cover T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : pushforward_ideal (chart_scheme T j hj I₀ E₀ s U₀ t).ι
        ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι)
      = s.toblowup_sequence.center t :=
    ideal_sheaf_data_comap_eta (s.toblowup_sequence.center t)
      (chart_scheme T j hj I₀ E₀ s U₀ t) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsub
  rw [boundary_subscheme_center_identity, lifted_closed_morphism_unfold]
  exact (ideal_sheaf_data_comap_trans (chart_scheme T j hj I₀ E₀ s U₀ t).ι
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
    ((s.toblowup_sequence.center t).comap (chart_scheme T j hj I₀ E₀ s U₀ t).ι)
    (s.toblowup_sequence.center t) h1).symm

end section_name_8

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
