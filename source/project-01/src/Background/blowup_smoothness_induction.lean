import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.colon_ideal_sheaf
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.closed_immersion_comap
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.ideal_sheaf_sup_pullback
import Background.ideal_sheaf_boundary_2
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_tower_morphism
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

theorem blowup_chart_step_compatibility (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t := by
  show (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.stratum_inclusion =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion)
  rw [scheme_tower.proj_succ, Category.assoc]

theorem kernel_of_succ_eq_step_map (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) :=
  lifted_filtration_kernel_formula (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t ht

namespace inductive_step_data_ideal_sheaf_boundary_tower

private theorem list_map_append_index_blowup_smoothness_induction.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem computable_succ_computable_function_closure_5 {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (ht : t < s.length) :
    inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr
  have blowup_down : normalized_blowup ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) :=
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).blowup_map t (by rw [hlen]; exact ht)
  have is_noetherian_obj : AlgebraicGeometry.IsNoetherian
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have noetherian_space_inst_2 : TopologicalSpace.NoetherianSpace
      ↥((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_locally_noetherian_3 : AlgebraicGeometry.IsLocallyNoetherian
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have is_noetherian_lift : AlgebraicGeometry.IsNoetherian
      ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.obj (t + 1)) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s (t + 1) (by omega)
  have h_locally_noetherian_2 : AlgebraicGeometry.IsLocallyNoetherian
      ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.obj (t + 1)) := inferInstance
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    h_divisor_resolution.smooth_2
  have ideal_containment_result : locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) :=
    h_divisor_resolution.ideal_containment_without_ker hlift ht
  have h_locally_generated_2 : locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ::
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) :=
    h_divisor_resolution.resolution_step_with_ker_inserted hlift ht
  have kernel_bound : Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t :=
    kernel_bounded_by_center hres hno T j hj I₀ E₀ s hpr t
  have h_ker_eq_5 : Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) :=
    kernel_of_succ_eq_step_map hres hno T j hj I₀ E₀ s hpr t ht
  have hps : truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t :=
    blowup_chart_step_compatibility hres hno T j hj I₀ E₀ s hpr t
  have h_smooth_atlas : AlgebraicGeometry.Smooth
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_preserved_under_composition_with_condition ideal_containment_result blowup_down
  have smooth_prop : AlgebraicGeometry.Smooth
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact h_smooth_atlas
  have tale_covering_condition_4 : tale_covering_condition (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)) := by
    rw [hps, scheme_tower.iterated_boundary_list_succ]
    exact well_ordering_preserved_under_comap
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) blowup_down h_divisor_resolution.tale_covering_condition_2 ideal_containment_result
  have j_lt_list_length : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).length := h_divisor_resolution.idx_lt
  have hidx : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)).length := by
    have h1 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).length = E₀.length + t :=
      scheme_tower.iterated_boundary_list_length _ _ _
    have h2 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)).length
        = E₀.length + (t + 1) := scheme_tower.iterated_boundary_list_length _ _ _
    omega
  have j_lt_iterated : j < (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).map
      (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact j_lt_list_length
  have hj2 : j < ((((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).map
        (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have exists_index_x : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [h_ker_eq_5, ← h_divisor_resolution.boundary_eq_3]
    refine (List.getElem_of_eq
      (scheme_tower.iterated_boundary_list_succ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact list_map_append_index_blowup_smoothness_induction
      (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))
      [ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)]
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) j j_lt_list_length hj2
  have center_eq_comap_3 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).comap
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t]
    exact ideal_sheaf_data_map_comap_eq
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)).eraseIdx j =
      List.map (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) ++
        [ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [scheme_tower.iterated_boundary_list_succ, List.eraseIdx_append_of_lt_length j_lt_iterated, List.eraseIdx_map]
  have hB := list_comap_closed_immersion
    (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.blowup_sequence_step t)
    (tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t) h_ker_eq_5
    (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) h_locally_generated_2 kernel_bound blowup_down
  have h_list_map : List.map
      (fun D => D.comap (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, h_divisor_resolution.h_invariant_2, center_eq_comap_3]
    exact (s.h_tower t ht).symm
  have h_val_equiv : ∀ l, l ≤ T.mult →
      truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => h_divisor_resolution.ideal_power_bound_blowup_smoothness_induction h_u_exists_4 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    scheme_tower.iterated_ideal_divisibility (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr)
      (iterated_integral_closure T.base T.stratum_inclusion l I₀) (T.mult - l) t
      (h_divisor_resolution.existence_of_lift_ideal h_u_exists_4 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, h_list_map, tale_covering_condition_4, exists_index_x, smooth_prop⟩
  · intro l hl i hi
    by_cases is_match_at : i < t
    · exact h_divisor_resolution.h_mult_bound_3 l hl i is_match_at
    · have h_level_bound_3 : i = t := by omega
      rw [h_level_bound_3]
      exact h_divisor_resolution.existence_of_lift_ideal       h_u_exists_4 hm hV hlift ht l hl
  · intro h_intro_vars_2 h_intro_80 n hn
    have alg_geom_smooth : AlgebraicGeometry.Smooth
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_intro_vars_2
    have locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_intro_80
    have hest : ∀ m, m < T.mult →
        iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) m
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, iterate_colon_ideal_sheaf T.base
            (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [step_zero_equals_center]
      exact h_divisor_resolution.derivation_polynomial_eval_valuation_bound m hm'
    have key := smooth_pullback_ideal_sheaf_estimate
      T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t))
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)
      h_locally_generated_2 kernel_bound blowup_down T.mult
      (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) h_val_equiv hest
      (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : iterated_integral_closure T.base
          (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1)) =
        iterated_integral_closure T.base
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) n
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [step_zero_equals_center]
      exact construction_independent_of_point
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
          truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, iterate_colon_ideal_sheaf T.base
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
          (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, iterate_colon_ideal_sheaf T.base
          (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [h_ker_eq_5]
      exact iSup_congr fun l => iSup_congr fun _ =>
        construction_independent_of_point_with_ideal
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
          (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end inductive_step_data_ideal_sheaf_boundary_tower

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
