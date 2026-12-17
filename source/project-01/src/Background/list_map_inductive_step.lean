import Mathlib
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_comap_support_3
import Background.scheme_structure_morphism
import Background.colon_ideal_sheaf
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.closed_immersion_comap
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.ideal_sheaf_normalization
import Background.ideal_sheaf_sup_pullback
import Background.ideal_sheaf_boundary_2
import Background.blowup_smoothness_induction
import Background.iterated_open_set_scheme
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

namespace inductive_invariant_structure

private theorem list_map_append_nth {α β : Type*} (f : α → β) (L : List α) (filtration_conjugation_approximation : List β)
    (L' : List β) (hL : L' = L.map f ++ filtration_conjugation_approximation) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem computable_succ_computable_function_closure_5 {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition}
    {U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens} {t : ℕ}
    (hinv : inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (ht : t < s.length) :
    inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have h_smooth_29 : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_2
  have aeval_cone_gen_resultant : AlgebraicGeometry.IsNoetherian ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t) :=
    chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr t (by omega)
  have is_noetherian_obj : AlgebraicGeometry.IsNoetherian ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have is_noetherian_lift : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term (t + 1)) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s (t + 1) (by omega)
  have h_family_bound_2 : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term t) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    lifted_closed_morphism_is_closed_immersion T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have h_closed_immersion_6 : AlgebraicGeometry.IsClosedImmersion
      (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    lifted_closed_morphism_is_closed_immersion T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length := by
    rw [boundary_subscheme_length_preserved]; exact ht
  have hπ := (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).blowup_map t htd
  have h_intro_var_45 := kernel_le_center hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have h_resolution_step := hinv.resolution_step_with_ker_inserted hlift hm hV hU hsupp ht
  have ideal_containment_result := hinv.ideal_containment_without_ker hlift hm hV hU hsupp ht
  have smooth_instance_4 : AlgebraicGeometry.Smooth
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_preserved_under_composition_with_condition h_resolution_step hπ
  have hps : truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t :=
    blowup_chart_step_compatibility hres hno T j hj I₀ E₀ s hpr t
  have h_gen_generic_preserve : Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    lifted_morphism_kernel_recursion T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1)).length := by
    have h := hinv.idx_lt
    rw [scheme_tower.iterated_boundary_list_length] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.h_mult_bound_3 l hl i h
    · subst h
      exact hinv.existence_of_lift_ideal h_u_exists_4 hm hV hlift hU hsupp ht l hl
  · intro h_intro_80 n hn
    have hest : ∀ m, m < T.mult →
        iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) m
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, iterate_colon_ideal_sheaf T.base
            (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m h_m_lt_card
      rw [step_zero_equals_center]
      exact hinv.derivation_polynomial_eval_valuation_bound m h_m_lt_card
    have hK : ∀ l, l ≤ T.mult →
        truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ≤
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.ideal_power_bound_blowup_smoothness_induction h_u_exists_4 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact scheme_tower.iterated_ideal_divisibility _ _ _ _
        (hinv.existence_of_lift_ideal h_u_exists_4 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (complement_support_inclusion_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian _ _ _
    have key := smooth_pullback_ideal_sheaf_estimate
      T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) h_resolution_step h_intro_var_45 hπ T.mult
      (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1)) =
        iterated_integral_closure T.base
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1)) :=
      construction_independent_of_point _ _ hps _ _
    have e2 : ∀ l : ℕ,
        iterate_colon_ideal_sheaf T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          iterate_colon_ideal_sheaf T.base
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
              truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
            (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [h_gen_generic_preserve]
      exact construction_independent_of_point_with_ideal _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1) =
        truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (step_zero_equals_center hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := scheme_tower.iterated_boundary_list_succ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)).length := by
      simpa using hinv.idx_lt
    have h_center_comap : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).comap
        (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (span_power T j hj I₀ E₀ s U₀ t).ι := by
      rw [center_eq_comap_of_support T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact ideal_sheaf_data_map_comap_eq _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      list_comap_closed_immersion (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
        (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ t)
        (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (iterated_open_transition_morphism T j hj I₀ E₀ s U₀ t)
        (lifted_morphism_compat_map T j hj I₀ E₀ s hres hno hpr U₀ t) h_gen_generic_preserve
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) h_resolution_step h_intro_var_45 hπ,
      boundary_succ_recursion T j hj I₀ E₀ s U₀ hV t ht, h_center_comap]
    refine normalize_map_append_singleton_congr _ ?_ _ _ _ hinv.h_invariant_2
    exact ideal_sheaf_smooth_resolution.pullback_ideal_top_is_top _ _
  · rw [hps, scheme_tower.iterated_boundary_list_succ]
    exact well_ordering_preserved_under_comap _ _ _ _ hπ hinv.tale_covering_condition_2 ideal_containment_result
  · rw [h_gen_generic_preserve, ← hinv.boundary_eq_3]
    exact list_map_append_nth
      (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t))
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)
      [ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)]
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (t + 1))
      (scheme_tower.iterated_boundary_list_succ _ E₀ t) j hinv.idx_lt hidx
  · rw [hps]
    exact smooth_instance_4

end inductive_invariant_structure

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
