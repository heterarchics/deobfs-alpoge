import Mathlib
import Background.ideal_sheaf_comap_support
import Background.scheme_presheaf_morphism
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.going_down_krull_dim
import Background.stalk_ideal_germ
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.closed_immersion_pullback
import Background.ideal_sheaf_restriction_3
import Background.divisor_cover_construction
import Background.resolution_singularity_inductive
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_data_congruence (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_local_covering_condition k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem ideal_sheaf_data_congruence_with_lft (k : Type u) [inst_field : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (choice_I2_lower_bound : AlgebraicGeometry.LocallyOfFiniteType p)
    (choice_alpha_exponential_bound : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @ideal_sheaf_local_covering_condition k inst_field P p choice_I2_lower_bound A μ H) :
    @ideal_sheaf_local_covering_condition k inst_field P p' choice_alpha_exponential_bound A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem ideal_sheaf_data_iso_invariant (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : ideal_sheaf_local_covering_condition k q A m H) :
    ideal_sheaf_local_covering_condition k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : iterate_ideal_sheaf_op k (e.hom ≫ q) (A.comap e.hom) m
      = (iterate_ideal_sheaf_op k q A m).comap e.hom := by
    rw [iterate_ideal_sheaf_op_unfold, iterate_ideal_sheaf_op_unfold]
    exact smooth_rank_stratification_comap k q e.hom (m - 1) A
  rw [ideal_sheaf_local_covering_iff] at h
  rw [ideal_sheaf_local_covering_iff]
  intro x
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases p_j_eq_two_false with ⟨hdisj, htop⟩ | ⟨n, c, j, h_sub_map_le_sub, unitary_inverse_product⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' ideal_sheaf_vanishing_set A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [nth_level_comap_preimage]
      exact hd
    · rw [comap_domain_eq_comap_resLE, htop]
      simp
  · right
    refine ⟨n, tale_chart_data.image_indices q e c, j, ?_, ?_⟩
    · rw [comap_domain_eq_comap_resLE, h_sub_map_le_sub, tale_chart_data.chart_subset_comap_iso]
    · rw [cover_element_bounded_iff_inequality] at unitary_inverse_product
      rw [cover_element_bounded_iff_inequality, tale_chart_data.chart_subset_comap_iso, hmax, comap_domain_eq_comap_resLE]
      exact Scheme.IdealSheafData.comap_mono _ unitary_inverse_product

theorem boundary_chain_ideal_sheaf_data_step (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (S : torsion_data.{u}) (boolean_component_weight : S.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @ideal_sheaf_local_covering_condition S.base _ S.scheme S.stratum_inclusion boolean_component_weight.locally_finite_type_13
      S.ideal S.mult H)
    (u : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.stratum_inclusion)] :
    ideal_sheaf_local_covering_condition S.base (u.proj t ≫ S.stratum_inclusion) (u.ideal t) S.mult
      (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H t) := by
  have h_intro_87 : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.stratum_inclusion) := by
    intro i hi
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (u.to_ideal_sheaf_data.composed_projection i) :=
      tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds boolean_component_weight u.to_ideal_sheaf_data i
        (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hi)
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq] at aeval_homogeneous_scaling_span_integrality_transcendence
    exact smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 aeval_homogeneous_scaling_span_integrality_transcendence
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.stratum_inclusion),
        @ideal_sheaf_local_covering_condition S.base _ _ (u.proj i ≫ S.stratum_inclusion) inst
          (u.ideal i) S.mult (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.stratum_inclusion) := by
          rw [← u.proj_zero]
          exact inst
        refine ideal_sheaf_data_congruence_with_lft S.base hiso inst ?_ (u.derivation_closed_ideal_is_zero).symm
          (divisor_cover_construction.iterate_ideal_sheaf_zero u H).symm
          (@ideal_sheaf_data_iso_invariant S.base _ _ _ S.stratum_inclusion boolean_component_weight.smooth
            boolean_component_weight.locally_finite_type_13 u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have h_locally_finite_type_5 : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.stratum_inclusion) :=
          h_intro_87 j (le_of_lt hjl)
        have h_locally_finite_type_10 : AlgebraicGeometry.LocallyOfFiniteType (u.to_ideal_sheaf_data.composed_projection j) := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq]
          exact h_locally_finite_type_5
        have locally_finite_type_11 : AlgebraicGeometry.LocallyOfFiniteType
            (u.to_ideal_sheaf_data.composed_projection (j + 1)) := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq]
          exact inst
        have hlt : j < u.to_ideal_sheaf_data.toblowup_sequence.length := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]
          exact hjl
        have hadm := ideal_sheaf_data_congruence_with_lft S.base h_locally_finite_type_5 h_locally_finite_type_10
          (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq u j).symm
          (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq u j).symm
          (rfl : divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j = divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j)
          (ih (le_of_lt hjl) h_locally_finite_type_5)
        have reduce_polynomial_identity_to_S := @inductive_hypothesis_for_resolution.smoothness_transfers_along_tower h_nonzero_points_sum S boolean_component_weight add_order_eq_n u.to_ideal_sheaf_data
          j hlt h_locally_finite_type_10 locally_finite_type_11 (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j) hadm
        have kernel_ball_eq : ideal_sheaf_data_ker_of_morphism (u.to_ideal_sheaf_data.blowup_sequence_step j) (u.to_ideal_sheaf_data.center j)
            (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j) = divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H (j + 1) := by
          simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq,
            divisor_cover_construction.iterate_ideal_sheaf_succ]
          rfl
        exact ideal_sheaf_data_congruence_with_lft S.base locally_finite_type_11 inst
          (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq u (j + 1))
          (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq u (j + 1)) kernel_ball_eq reduce_polynomial_identity_to_S
  exact key t ht (h_intro_87 t ht)

private theorem reduced_subscheme_radical_le_ideal {X : Scheme.{u}} (I : X.IdealSheafData)
    (h_main_bound_2 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := h_main_bound_2
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq existence_of_differentiable_determinant_function.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq existence_of_differentiable_determinant_function)

theorem boundary_chain_vanishing_ideal_membership (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (S : torsion_data.{u}) (boolean_component_weight : S.good_hypotheses)
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @ideal_sheaf_local_covering_condition S.base _ S.scheme S.stratum_inclusion boolean_component_weight.locally_finite_type_13
      S.ideal S.mult H)
    (u : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (h0 : tale_covering_condition (u.proj 0 ≫ S.stratum_inclusion) [divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    tale_covering_condition (u.proj t ≫ S.stratum_inclusion)
      (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.stratum_inclusion) := by
    intro i hi
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (u.to_ideal_sheaf_data.composed_projection i) :=
      tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds boolean_component_weight u.to_ideal_sheaf_data i
        (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hi)
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq] at aeval_homogeneous_scaling_span_integrality_transcendence
    exact aeval_homogeneous_scaling_span_integrality_transcendence
  have v_le_bound_expr : ∀ i : ℕ, i < u.length →
      divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H i ≤ u.center i := by
    intro i hi
    have smooth_projection : AlgebraicGeometry.Smooth (u.proj i ≫ S.stratum_inclusion) := hsmooth i (le_of_lt hi)
    have h_locally_finite_type_11 : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.stratum_inclusion) :=
      smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 smooth_projection
    have hcz : CharZero S.base := boolean_component_weight.charZero
    have hadm := boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum S boolean_component_weight add_order_eq_n H hH u i (le_of_lt hi)
    have hcos := hadm.support_subset_of_relation boolean_component_weight.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.h_tower_cond i hi) hcos
    have support_subset_insert : (u.center i).support ≤ (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp support_subset_insert
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have h_smooth_22 : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.stratum_inclusion)) := u.boundary_chart_smooth_morphism i hi
    have h_main_bound_2 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      smooth_over_field_implies_reduced_instance ((u.center i).subschemeι ≫ (u.proj i ≫ S.stratum_inclusion))
    exact le_trans h1 (reduced_subscheme_radical_le_ideal (u.center i) h_main_bound_2)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have h_degree_bound_3 : j ≤ u.length := le_of_lt hjl
      have smooth_composite : AlgebraicGeometry.Smooth (u.proj j ≫ S.stratum_inclusion) := hsmooth j h_degree_bound_3
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.stratum_inclusion) :=
        smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 smooth_composite
      have infimum_bound : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds boolean_component_weight u.to_ideal_sheaf_data (j + 1)
          (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have tale_covering_4 : tale_covering_condition (u.proj j ≫ S.stratum_inclusion)
          (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j :: (u.boundary j).drop S.boundary.length) := ih h_degree_bound_3
      have threshold_bound_2 : locally_generated_by_chart (u.proj j ≫ S.stratum_inclusion) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have term_zudnvw := u.boundary_chart_satisfies_condition j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at term_zudnvw
        exact locally_generated_by_chart.relation_drop_prefix term_zudnvw
      have hcons : locally_generated_by_chart (u.proj j ≫ S.stratum_inclusion) (u.center j)
          (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j :: (u.boundary j).drop S.boundary.length) := by
        have h_smooth_frac : AlgebraicGeometry.Smooth (u.to_ideal_sheaf_data.composed_projection j) := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq]
          exact smooth_composite
        have hlt : j < u.to_ideal_sheaf_data.toblowup_sequence.length := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]
          exact hjl
        have tale_covering : tale_covering_condition (u.to_ideal_sheaf_data.composed_projection j)
            (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq]
          exact tale_covering_4
        have h_chart_generated : locally_generated_by_chart (u.to_ideal_sheaf_data.composed_projection j) (u.to_ideal_sheaf_data.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
          exact threshold_bound_2
        have ideal_sheaf_bound : divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j ≤ u.to_ideal_sheaf_data.center j := by
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq]
          exact v_le_bound_expr j hjl
        have hres := @inductive_hypothesis_for_resolution.smoothness_preserved_extending_list h_nonzero_points_sum S u.to_ideal_sheaf_data j hlt h_smooth_frac
          (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j) ((u.boundary j).drop S.boundary.length)
          tale_covering h_chart_generated ideal_sheaf_bound
        rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq] at hres
        exact hres
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (ideal_sheaf_data_ker_of_morphism (u.map j) (u.center j)) ++
            [ideal_sheaf_data_comap (u.map j) (u.center j)] :=
        u.boundary_succ_drop_decomposition hjl S.boundary.length
          (by rw [u.boundary_length_formula j h_degree_bound_3]; omega)
      rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, divisor_cover_construction.iterate_ideal_sheaf_succ, u.proj_succ j, Category.assoc]
      exact well_ordering_cons_preserved_under_comap (u.proj j ≫ S.stratum_inclusion) (u.map j)
        (u.center j) (divisor_cover_construction.iterate_ideal_sheaf_along_sequence u H j)
        ((u.boundary j).drop S.boundary.length) (u.blowup_map j hjl) tale_covering_4 hcons

end ideal_sheaf_smooth_resolution

end
