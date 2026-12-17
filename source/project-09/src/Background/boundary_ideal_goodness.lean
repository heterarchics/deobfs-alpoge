import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.comap_ideal_sheaf
import Background.ideal_sheaf_conditions_2
import Background.ideal_sheaf_decomposition
import Background.isovariant_data_transport
import Background.boundary_support_sets
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.resolution_singularity_inductive
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def is_good_ideal_data {k : Type u} [Field k] (D : isov_data_structure.{u} k) : Prop :=
  ideal_sheaf_relation_aux D.ratio_preimage_under_embedding D.stratum_inclusion D.ideal 1 D.boundary_support_set_isovariant_data_transport D.center

theorem is_good_ideal_data_is_monotone (k : Type u) [Field k] :
    transport_invariant (fun D : isov_data_structure.{u} k => is_good_ideal_data D) := by
  intro D A e hD
  show ideal_sheaf_relation_aux (D.image_indices e).ratio_preimage_under_embedding (D.image_indices e).stratum_inclusion (D.image_indices e).ideal 1
      (D.image_indices e).boundary_support_set_isovariant_data_transport (D.image_indices e).center
  rw [isov_data_structure.transport_structure_map_eq, isov_data_structure.transport_ideal_eq, isov_data_structure.transport_center_eq,
    isov_data_structure.boundary_support_set_under_equiv]
  exact ideal_sheaf_relation_aux.predicate_invariant_under_iso_ideal_sheaf_smooth_resolution_3 e hD

namespace stratification_ideal_multiplicity

def resolution_goodness_condition (hinv : ideal_sheaf_data_compat_class.{u}) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (P : ℕ → Prop)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion),
    ∀ main_conjunction_third_group_holds : (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).tower_conditions
        ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
        ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
        ((boundary_chain_full_length T h.valid hinv A).boundary (boundary_chain_full_length T h.valid hinv A).length),
      ∀ i < (A 0 (finite_type_extension T h.valid hinv A hft)).length,
        is_good_ideal_data
          ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
              (boundary_chain_full_length T h.valid hinv A) hft
              [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
                (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
              (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
              (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i)

private theorem boundary_zero_membership {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toscheme_tower.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem boundary_support_lift {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, left_kernel_of_one_minus_eps, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, left_kernel_of_one_minus_eps, hJx⟩
  have h2 := u.boundary_support_preimage_subset hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem boundary_support_induction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (reduce_polynomial_identity_to_S : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact boundary_support_lift u hN hn' x (ih (le_of_lt hn') _ (reduce_polynomial_identity_to_S n hn' x hx))

private theorem tower_goodness_from_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (reduce_polynomial_identity_to_S : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (center_eq_comap_3 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, is_good_ideal_data (u.tower_step_to_data i) := by
  intro i hi
  refine ideal_sheaf_relation_aux.mk_2 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, left_kernel_of_one_minus_eps, hJx⟩ := boundary_support_induction u hN D hD0 reduce_polynomial_identity_to_S i (le_of_lt hi) x (center_eq_comap_3 i hi hx')
  exact (isov_data_structure.boundary_support_set_iff (u.tower_step_to_data i) x).2 ⟨J, left_kernel_of_one_minus_eps, hJx⟩

private theorem goodness_preserved_under_step (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (hspec : boundary_step_inductive_hypothesis P j (A j) B)
    (T S : torsion_data.{u}) (hV : S.good_hypotheses) (hdim : S.dim ≤ T.dim) (wronskian_vanishing_membership : P T.dim)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, is_good_ideal_data (s.tower_step_to_data i)) :
    ∀ i < (divisor_cover_construction.conditional_resolution_step hinv T (blowup_boundary_convergence.constant_family_selector A T) S s [] 0 j).length,
      is_good_ideal_data
        ((divisor_cover_construction.conditional_resolution_step hinv T (blowup_boundary_convergence.constant_family_selector A T) S s [] 0
          j).tower_step_to_data i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) :=
    locally_of_finite_type_2 h_nonzero_points_sum S hV s s.length le_rfl
  have h_covering_condition_5 : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion) (s.boundary s.length) := by
    have h0 := (h_nonzero_points_sum.resolution_hypothesis_2 S hV s.to_ideal_sheaf_data s.length le_rfl).tale_covering_3
    rw [torsion_data.tower_succ_eq, torsion_data.tower_succ_boundary_eq,
      deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq] at h0
    exact h0
  have h_regular_embedding_2 : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact h_covering_condition_5
  have hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).good_hypotheses :=
    validity_preserved_under_construction h_nonzero_points_sum S hV s hft [] 0 h_regular_embedding_2
  have h_dim_le_4 : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim ≤ T.dim :=
    h_nonzero_points_sum.blowup_dim_bounded hV s hft [] 0 hdim
  have h_transpose_commute : P (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim := hmono _ _ h_dim_le_4 wronskian_vanishing_membership
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    deformation_data_ideal_sheaf_smooth_resolution.boundary_length_formula s s.length le_rfl
  have upper_half_eq : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have psi_maps_into_b := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_intro_var2 := stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_mem_filter_5 : j < (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.length := by
    rw [atlas_tower_lift_construction.extend_scheme_boundary_eq]
    exact upper_half_eq
  obtain ⟨derivation_structure_standard_etale_charts, bv, -, hD0, center_eq_comap_3, hbt, derivation_extra, -, -⟩ :=
    hspec.shape (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0) hVc h_transpose_commute psi_maps_into_b h_intro_var2 h_mem_filter_5
  obtain ⟨main_conjunction_third_group_holds, heq, -⟩ :=
    stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A B j hspec
      (blowup_boundary_convergence.constant_family_selector A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      h_dim_le_4 h_transpose_commute hVc upper_half_eq hsep
  rw [heq]
  intro i hi
  refine deformation_data_ideal_sheaf_smooth_resolution.concat_preserves_transport_invariant s _ hinv (fun diophantine_approx_class => is_good_ideal_data diophantine_approx_class)
    (is_good_ideal_data_is_monotone S.base) hs ?_ i hi
  have rank_composition_eq : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary = s.boundary s.length := by
    rw [atlas_tower_lift_construction.extend_scheme_boundary_eq]
    simp
  have h_t2_in_e : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.get ⟨j, h_mem_filter_5⟩ ∈
      s.boundary s.length := by
    rw [← rank_composition_eq]
    exact List.getElem_mem h_mem_filter_5
  refine tower_goodness_from_boundary _ ?_ derivation_structure_standard_etale_charts ?_ ?_ ?_
  · intro n hn
    exact locally_noetherian_after_construction h_nonzero_points_sum S hV s hft [] 0 hVc
      (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)) n hn
  · exact boundary_zero_membership
      ((scheme_tower.to_diagram (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).toblowup_sequence).build_tower_object
        (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult (s.boundary s.length) main_conjunction_third_group_holds)
      (derivation_structure_standard_etale_charts 0) ((atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.get ⟨j, h_mem_filter_5⟩) h_t2_in_e hD0
  · intro n hn x hx
    by_cases corollary_Q : bv = true ∧ n = 0
    · have h_d_ge_one : derivation_structure_standard_etale_charts (n + 1) = (derivation_structure_standard_etale_charts n).comap
          ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).blowup_sequence_step n) := by
        obtain ⟨h_discriminant_bound_2, rfl⟩ := corollary_Q
        exact (hbt h_discriminant_bound_2).2.2
      rw [h_d_ge_one] at hx
      have hx2 : x ∈ ((derivation_structure_standard_etale_charts n).comap
          ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).blowup_sequence_step n)).support := hx
      exact (comap_ideal_sheaf_support _ _ x).1 hx2
    · rw [derivation_extra n hn corollary_Q] at hx
      exact transform_support_subset_preimage _ _ _ hx
  · exact center_eq_comap_3

theorem goodness_of_resolution_step (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (h_analytic_at_8 : resolution_goodness_condition hinv A P T h) (h_mult_ge_one : T.mult = 1) (t : ℕ)
    (ht : t <
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).length) :
    ideal_sheaf_relation_aux
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.blowup_sequence_term t)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
          (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.ideal t) 1
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.boundary_support_union t)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.center t) := by
  have hV : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses := restricted_stratum_nonempty h_nonzero_points_sum P T h
  have hO := ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have h_dim_eq_sd : (atlas_tower_lift_construction.atlas_chart_object T h.valid).dim ≤ T.dim :=
    h_nonzero_points_sum.restricted_scheme_dim_le_total T h.valid
  have main : ∀ j : ℕ, j ≤ (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length →
      ∀ i < (divisor_cover_construction.recursive_boundary_sequence hinv T (blowup_boundary_convergence.constant_family_selector A T)
          (atlas_tower_lift_construction.atlas_chart_object T h.valid) j).length,
        is_good_ideal_data ((divisor_cover_construction.recursive_boundary_sequence hinv T (blowup_boundary_convergence.constant_family_selector A T)
          (atlas_tower_lift_construction.atlas_chart_object T h.valid) j).tower_step_to_data i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [atlas_tower_lift_construction.iterate_zero_eq] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length := hn
        rw [atlas_tower_lift_construction.iterate_succ_eq]
        exact goodness_preserved_under_step h_nonzero_points_sum hinv P hmono A B n (hspec n) T
          (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV h_dim_eq_sd h.dim_bound hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, main_conjunction_third_group_holds, heq, -⟩ := main_existence_finite_type_tower h_nonzero_points_sum hinv P hmono A B hspec T h
  have key : ∀ i < (atlas_tower_lift_construction.pullback_state T h.valid hinv
      (blowup_boundary_convergence.constant_family_selector A T)).length,
      is_good_ideal_data ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).tower_step_to_data i) := by
    rw [heq]
    intro i hi
    exact deformation_data_ideal_sheaf_smooth_resolution.concat_preserves_transport_invariant _ _ hinv (fun diophantine_approx_class => is_good_ideal_data diophantine_approx_class)
      (is_good_ideal_data_is_monotone (atlas_tower_lift_construction.atlas_chart_object T h.valid).base)
      (main _ le_rfl) (h_analytic_at_8 hft main_conjunction_third_group_holds) i hi
  have hk := key t ht
  unfold is_good_ideal_data at hk
  rw [deformation_data_ideal_sheaf_smooth_resolution.boundary_support_set_of_step] at hk
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq]
  exact hk

end stratification_ideal_multiplicity

end ideal_sheaf_smooth_resolution

end
