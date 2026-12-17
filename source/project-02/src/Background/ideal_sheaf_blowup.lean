import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.pullback_flat_equivalence
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.comap_iso_ideal_sheaf
import Background.divisor_cover_construction
import Background.ideal_sheaf_vanishing_transfer
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_support_equals_subscheme_range {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem top_ideal_sheaf_subscheme_is_empty (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (⊤ : X.IdealSheafData)).mp rfl
  rw [ideal_sheaf_support_equals_subscheme_range] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem ideal_sheaf_trivial_if_image_trivial {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : pushforward_ideal σ J = ⊤) : J = ⊤ := by
  have existence_of_differentiable_determinant_function : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← pushforward_ideal_unfold]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, existence_of_differentiable_determinant_function])
  have morphism_evaluation_at_points : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (top_ideal_sheaf_subscheme_is_empty X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty, ideal_sheaf_support_equals_subscheme_range,
    Set.range_eq_empty_iff]
  exact morphism_evaluation_at_points

private theorem boundary_empty_preserved_under_operation (T : torsion_data.{u}) (h : T.boundary = []) :
    (divisor_cover_construction.remove_top_boundary T).boundary = [] := by
  unfold divisor_cover_construction.remove_top_boundary
  simp [h]

private theorem mult_one_implies_property (T : torsion_data.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion) (h : T.mult = 1) :
    T.finite_type_multiplicity_condition hft := by
  unfold torsion_data.finite_type_multiplicity_condition
  simp only [h]
  apply ideal_sheaf_power_condition_base

private theorem uniform_family_heq {S₁ S₂ : torsion_data.{u}} (h : S₁ = S₂)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : HEq (L S₁).toblowup_sequence (L S₂).toblowup_sequence := by
  cases h
  rfl

namespace blowup_boundary_convergence

theorem main_inductive_step_blowup_boundary_convergence
    (hinv : ideal_sheaf_data_compat_class.{u}) (P Q : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A)
    (inductive_hyp : resolution_inductive_statement hinv P A L)
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) L)
    (ideal_restriction_norm_bound : tower_induction_hypothesis Q L L')
    (h_induction_hypothesis : ∀ a b : ℕ, a < b → P b → Q a)
    (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) (hP : P T.dim) (add_order_eq_n : T.multiplicity_bound_torsion_data_pullback_tower)
    (imag_part_bound : T.boundary = []) (h_nonzero_conductor : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.stratum_inclusion = q)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ideal_sheaf_smooth_over_field T.stratum_inclusion (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (good_hypotheses_8 : (T.subst Y q J []).good_hypotheses)
    (h_dim_lt_2 : (T.subst Y q J []).dim < T.dim)
    (h_ideal_eq_pushforward : T.ideal = pushforward_ideal e J) :
    filtration_descends_along_closed_immersion e (L (T.subst Y q J [])).toblowup_sequence
      (apply_inverse_to_family hinv A T).toblowup_sequence := by
  have h_base_change_4 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) :=
    (torsion_data.multiplicity_bound_iff T).mp add_order_eq_n
  have h_dim_le_2 : Q (T.subst Y q J []).dim := h_induction_hypothesis _ _ h_dim_lt_2 hP
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have hlen0 : (apply_inverse_to_family hinv A T).length = 0 :=
      empty_vanishing_implies_zero_length hinv P A T frame_derivative_formula hP h_base_change_4 hemp
    have h1 : ideal_sheaf_vanishing_set T.ideal 1 = ∅ := by
      rw [← h_nonzero_conductor]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ ideal_sheaf_vanishing_set T.ideal 1 := (ideal_sheaf_vanishing_one_iff_support T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have h_ideal_eq_9 : J = ⊤ := by
      refine ideal_sheaf_trivial_if_image_trivial e J ?_
      rw [← h_ideal_eq_pushforward]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine ideal_restriction_norm_bound.h_valid_tower (T.subst Y q J []) good_hypotheses_8 h_dim_le_2 ?_
      rw [torsion_data.subst_ideal_eq, torsion_data.subst_mult_eq, h_ideal_eq_9, h_nonzero_conductor]
      exact ideal_sheaf_vanishing_top_empty 1 le_rfl
    exact filtration_descends_along_closed_immersion.cohen_macaulay_zero_length e _ _ hS hlen0
  · have kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : valid_induction_hypothesis P T := ⟨hP, h_base_change_4, kernel_nonzero, frame_derivative_formula⟩
    have h_diff_implies_strict : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := hH.remove_top_boundary inductive_hyp
    have h_exists_bound : (divisor_cover_construction.remove_top_boundary T).boundary = [] := boundary_empty_preserved_under_operation T imag_part_bound
    have local_smoothness_2 : (divisor_cover_construction.remove_top_boundary T).mult = 1 := h_nonzero_conductor
    have h_bilinear_bound_3 : e ≫ (divisor_cover_construction.remove_top_boundary T).stratum_inclusion = q := hq
    have h_smooth_25 : ideal_sheaf_smooth_over_field (divisor_cover_construction.remove_top_boundary T).stratum_inclusion (Scheme.Hom.ker e) := aeval_homogeneous_scaling_span_integrality_transcendence
    have h_ball_sphere_product : ((divisor_cover_construction.remove_top_boundary T).subst Y q J []).good_hypotheses := good_hypotheses_8
    have remove_top_boundary_ideal_2 : (divisor_cover_construction.remove_top_boundary T).ideal = pushforward_ideal e J := h_ideal_eq_pushforward
    have hci : @IsClosedImmersion Y (divisor_cover_construction.remove_top_boundary T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have h_intro_var3 : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism (divisor_cover_construction.remove_top_boundary T) h_diff_implies_strict.valid)
        (construct_resolution_data hinv A (divisor_cover_construction.remove_top_boundary T) h_diff_implies_strict.valid).to_sphereLike
        (A 0 ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e])).toblowup_sequence :=
      h_nonzero_points_sum.exists_derivations_with_range_and_nonvanishing_conditions (divisor_cover_construction.remove_top_boundary T) h_diff_implies_strict h_exists_bound local_smoothness_2 Y q e h_bilinear_bound_3 h_smooth_25 J h_ball_sphere_product remove_top_boundary_ideal_2
    obtain ⟨d, hm, hpb, log_bound_2⟩ := existence_of_diagram_with_factorization hinv P A L h_nonzero_points_sum inductive_hyp T hH
    have homogeneous_lift_valuation_coefficient_matrix_encoding := inductive_hyp.inductive_step_2 (divisor_cover_construction.remove_top_boundary T) h_diff_implies_strict
    have hsurj := inductive_hyp.surjectivity_from_divisor_existence (divisor_cover_construction.remove_top_boundary T) h_diff_implies_strict
    have hequiv : d.to_sphereLike.filtration_isomorphic
        (A 0 ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e])).toblowup_sequence :=
      @morphism_respects_complexes.derivation_transfer _ _ _ homogeneous_lift_valuation_coefficient_matrix_encoding hsurj _ _ _ _ hpb h_intro_var3 (blowup_sequence.filtration_isomorphic_to_self _)
    have inverse_tow_eq : (apply_inverse_to_family hinv A T).toblowup_sequence = d.to_sphereLike := by
      rw [log_bound_2, ← atlas_tower_lift_construction.resolve_valid_eq_lift T d hm]
      exact atlas_tower_lift_construction.resolve_valid_underlying T d hm
    have term_sfqacx :
        (A 0 ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e])).toblowup_sequence.filtration_isomorphic
          (apply_inverse_to_family hinv A T).toblowup_sequence := by
      rw [inverse_tow_eq]
      exact hequiv.symm
    have circle_integrable : (closed_immersion_ker_isomorphic_to_source e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      closed_immersion_ker_iso_inverse_composed e
    have h_smooth_inv : AlgebraicGeometry.Smooth ((closed_immersion_ker_isomorphic_to_source e).inv) := inferInstance
    have h_surjective_11 : AlgebraicGeometry.Surjective ((closed_immersion_ker_isomorphic_to_source e).inv) := inferInstance
    have h_closed_ker := inductive_hyp.torsion_good_implies_2 T frame_derivative_formula Y q e hq J good_hypotheses_8 (closed_immersion_ker_isomorphic_to_source e).inv circle_integrable
    have h_good_hypotheses_4 : ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).good_hypotheses :=
      inductive_hyp.h_resolution_step_2 T frame_derivative_formula imag_part_bound Y q e hq aeval_homogeneous_scaling_span_integrality_transcendence
    have h_boundary_dim : P ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).dim := by
      rw [torsion_data.extend_dim_eq]
      exact hP
    have torsion_pullback_tower : ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).multiplicity_bound_torsion_data_pullback_tower := by
      rw [torsion_data.multiplicity_bound_iff]
      exact h_base_change_4
    have h_locally_finite_type : AlgebraicGeometry.LocallyOfFiniteType
        ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).stratum_inclusion :=
      h_good_hypotheses_4.locally_finite_type_13
    have base_eval_product : ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).mult = 1 := by
      rw [torsion_data.extend_mult_eq]
      exact local_smoothness_2
    have h_finite_mult : ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).finite_type_multiplicity_condition h_locally_finite_type :=
      mult_one_implies_property _ h_locally_finite_type base_eval_product
    have h_boundary_nonempty : 0 < ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]).boundary.length := by
      rw [torsion_data.extend_boundary_eq]
      exact Nat.zero_lt_one
    have h_mem_nhds_2 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).good_hypotheses := h_closed_ker.1
    have support_subset_erase : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).dim < T.dim := by
      rw [h_closed_ker.2]
      exact h_dim_lt_2
    have h_t_ideal : T.ideal
        = pushforward_ideal (Scheme.Hom.ker e).subschemeι
            (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) := by
      have h1 := compose_comap_iso (closed_immersion_ker_isomorphic_to_source e).inv
        (Scheme.Hom.ker e).subschemeι (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J)
      rw [comap_ker_closed_immersion_id, circle_integrable] at h1
      rw [h_ideal_eq_pushforward]
      exact h1
    have h_filtration_descends_2 : filtration_descends_along_closed_immersion (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
            (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) [])).toblowup_sequence
        (A 0 ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e])).toblowup_sequence :=
      (gauss_valuation_on_polynomials 0).pushforward ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e]) h_good_hypotheses_4
        h_boundary_dim torsion_pullback_tower h_finite_mult h_boundary_nonempty base_eval_product (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) h_mem_nhds_2 support_subset_erase h_t_ideal
    have kernel_subscheme_prop : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).dim := h_induction_hypothesis _ _ support_subset_erase hP
    have h_inv_comp : (closed_immersion_ker_isomorphic_to_source e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).stratum_inclusion = q := by
      have h0 : (closed_immersion_ker_isomorphic_to_source e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion) = q := by
        rw [← Category.assoc, circle_integrable]
        exact hq
      exact h0
    have h_subscheme_ker_bound : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).pullback_structure Y q
          (closed_immersion_ker_isomorphic_to_source e).inv).set_boundary []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J).comap (closed_immersion_ker_isomorphic_to_source e).inv) []
        = T.subst Y q J []
      rw [comap_ker_closed_immersion_id]
    have hbe : torsion_data.equivalent_non_top
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
          (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).pullback_structure Y q
            (closed_immersion_ker_isomorphic_to_source e).inv).boundary [] :=
      torsion_data.equivalent_non_top.id_2 []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).pullback_structure Y q
          (closed_immersion_ker_isomorphic_to_source e).inv).set_boundary []).good_hypotheses := by
      rw [h_subscheme_ker_bound]
      exact good_hypotheses_8
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).pullback_structure Y q
          (closed_immersion_ker_isomorphic_to_source e).inv).set_boundary []).dim := by
      rw [h_subscheme_ker_bound]
      exact h_dim_le_2
    have hstrict := @tower_induction_hypothesis.h_inductive_step_5 Q L L' ideal_restriction_norm_bound
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []) h_mem_nhds_2 kernel_subscheme_prop Y q ((closed_immersion_ker_isomorphic_to_source e).inv)
      h_smooth_inv h_surjective_11 h_inv_comp [] hbe hvalid' hQ'
    have h_comap_eq : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
        (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) []).pullback_structure Y q
          (closed_immersion_ker_isomorphic_to_source e).inv).set_boundary [])).toblowup_sequence
        = (L (T.subst Y q J [])).toblowup_sequence :=
      eq_of_heq (uniform_family_heq h_subscheme_ker_bound L)
    have respects_complexes : morphism_respects_complexes ((closed_immersion_ker_isomorphic_to_source e).inv)
        (L (T.subst Y q J [])).toblowup_sequence
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.stratum_inclusion)
            (pushforward_ideal (closed_immersion_ker_isomorphic_to_source e).inv J) [])).toblowup_sequence := by
      rw [← h_comap_eq]
      exact hstrict
    have filtration_descends : filtration_descends_along_closed_immersion e (L (T.subst Y q J [])).toblowup_sequence
        (A 0 ((divisor_cover_construction.remove_top_boundary T).set_boundary [Scheme.Hom.ker e])).toblowup_sequence :=
      filtration_descends_along_closed_immersion.admissible_composed_with_iso (closed_immersion_ker_isomorphic_to_source e).inv (Scheme.Hom.ker e).subschemeι e
        circle_integrable.symm respects_complexes h_filtration_descends_2
    exact filtration_descends_along_closed_immersion.lift_equiv_trans e filtration_descends term_sfqacx

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution
