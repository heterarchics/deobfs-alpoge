import Mathlib
import Background.filtration_nontrivial_index
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.smooth_closed_immersion_ext
import Background.smooth_base_change_finite_type
import Background.koszul_transition_maps
import Background.pullback_flat_equivalence
import Background.closed_immersion_resolution
import Background.flat_smooth_zariski_local
import Background.inductive_step_data
import Background.ideal_sheaf_support_5
import Background.pullback_naturality
import Background.pullback_ideal_sheaf_support
import Background.center_pullback_lift
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem smooth_morphism_ideal_extension_compatibility (E : resolution_algorithm_type.{u}) (C : inductive_step_data_structure.{u})
    (hinv : E.resolution_property_def) (h_resolution_compat : E.resolution_compatible_with_morphisms)
    (log_height_div : E.resolution_centers_nontrivial)
    (hS : smooth_closed_immersion_extension_prop.{u}) (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (h_regular_embedding_2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → tale_covering_condition q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.LocallyOfFiniteType analytic_shift_preservation] [AlgebraicGeometry.QuasiCompact analytic_shift_preservation]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation) :
    stratification_lift u (E k V analytic_shift_preservation (C.if_then_pick k V analytic_shift_preservation)) (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) := by
  obtain ⟨V'', h_v_double_prime, c, h_extracted_prop, h_bound_34, h_decomp_5, h_is_unit_result, h_final_condition, h_v_double_prime_2, construction_result,
      ⟨G', f, factor_decomp, h_second_component_11, hfcomp, h_bounded_height_13⟩, ⟨H', g, h_g_prop, h_g_exists, h_g_property_2, h_g_property⟩⟩ :=
    smooth_morphism_covering_lift hS eval_homogeneous_scaling_integral_nullstellensatz k (fun A q hq => h_regular_embedding_2 k A q hq)
      Y V indexed_family_pullback_along_sigma analytic_shift_preservation (C.if_then_pick k Y indexed_family_pullback_along_sigma) (C.integral_element_in_valuation_ring_monic_poly_invertibility_envelope k Y indexed_family_pullback_along_sigma) (C.if_then_pick k V analytic_shift_preservation) (C.integral_element_in_valuation_ring_monic_poly_invertibility_envelope k V analytic_shift_preservation) u r hu
  have := h_extracted_prop
  have := h_bound_34
  have := h_decomp_5
  have := h_is_unit_result
  have := h_final_condition
  have := h_v_double_prime_2
  have := h_second_component_11
  have := h_g_exists
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : stratification_lift (c ≫ u) (E k V'' h_v_double_prime G') (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) :=
    h_resolution_compat k Y V'' indexed_family_pullback_along_sigma h_v_double_prime (C.if_then_pick k Y indexed_family_pullback_along_sigma) G' f (c ≫ u) hfcomp h_bounded_height_13
  have s2 : stratification_lift c (E k V'' h_v_double_prime H') (E k V analytic_shift_preservation (C.if_then_pick k V analytic_shift_preservation)) :=
    h_resolution_compat k V V'' analytic_shift_preservation h_v_double_prime (C.if_then_pick k V analytic_shift_preservation) H' g c h_g_property_2 h_g_property
  have heq : (E k V'' h_v_double_prime G').filtration_isomorphic (E k V'' h_v_double_prime H') :=
    hinv k V'' h_v_double_prime G' H' factor_decomp.some h_g_prop.some
  have s2' : morphism_respects_complexes c (E k V'' h_v_double_prime H') (E k V analytic_shift_preservation (C.if_then_pick k V analytic_shift_preservation)) :=
    s2.lift_implies_equivalence_under_surjective
      (fun i hi => log_height_div k V analytic_shift_preservation (C.if_then_pick k V analytic_shift_preservation) i hi)
  have h_bounded_6 : morphism_respects_complexes u ((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u)
      (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) :=
    pullback_sequence_relation (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) u
  have hB' : stratification_lift u ((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement
      (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) := h_bounded_6.weak_morphism_implies_morphism
  have h_divisibility_4 : morphism_respects_complexes c
      ((((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement).pullback_koszul_complex c)
      (((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement) :=
    pullback_sequence_relation
      (((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement) c
  have hC : stratification_lift (c ≫ u)
      ((((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement).pullback_koszul_complex c)
      (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) := hB'.composition_of h_divisibility_4
  have heq2 : (E k V'' h_v_double_prime G').filtration_isomorphic
      ((((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement).pullback_koszul_complex c) := s1.lift_equiv_unique hC
  have hdesc : (E k V analytic_shift_preservation (C.if_then_pick k V analytic_shift_preservation)).filtration_isomorphic
      (((E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)).pullback_koszul_complex u).cover_refinement) :=
    morphism_respects_complexes.subset_lemma s2' h_divisibility_4 (heq.symm.trans heq2)
  exact hB'.lift_equiv_trans hdesc.symm

theorem ideal_extension_property_ideal_sheaf_smooth_resolution_2 (E : resolution_algorithm_type.{u})
    (C : inductive_step_data_structure.{u})
    (hinv : E.resolution_property_def) (h_resolution_compat : E.resolution_compatible_with_morphisms)
    (log_height_div : E.resolution_centers_nontrivial)
    (hS : smooth_closed_immersion_extension_prop.{u}) (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (h_regular_embedding_2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → tale_covering_condition q []) :
    smooth_invariant_open_immersion_property (E.resolution_from_algorithm_and_constructor C.if_then_pick) := by
  intro k _ _ Y V indexed_family_pullback_along_sigma analytic_shift_preservation _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact smooth_morphism_ideal_extension_compatibility E C hinv h_resolution_compat log_height_div hS eval_homogeneous_scaling_integral_nullstellensatz h_regular_embedding_2 k Y V indexed_family_pullback_along_sigma analytic_shift_preservation
    φ 0 hφ

theorem ideal_extension_property_ideal_sheaf_smooth_resolution_3 (E : resolution_algorithm_type.{u})
    (C : inductive_step_data_structure.{u})
    (hinv : E.resolution_property_def) (h_resolution_compat : E.resolution_compatible_with_morphisms)
    (log_height_div : E.resolution_centers_nontrivial)
    (hS : smooth_closed_immersion_extension_prop.{u}) (eval_homogeneous_scaling_integral_nullstellensatz : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (h_regular_embedding_2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → tale_covering_condition q []) :
    smooth_invariant_etale_surjective_property (E.resolution_from_algorithm_and_constructor C.if_then_pick) := by
  intro k _ _ Y W indexed_family_pullback_along_sigma w_is _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : stratification_lift φ (E k W w_is (C.if_then_pick k W w_is)) (E k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma)) :=
    smooth_morphism_ideal_extension_compatibility E C hinv h_resolution_compat log_height_div hS eval_homogeneous_scaling_integral_nullstellensatz h_regular_embedding_2 k Y W indexed_family_pullback_along_sigma w_is
      φ 0 hφ
  exact hpb.lift_implies_equivalence_under_surjective
    (fun i hi => log_height_div k Y indexed_family_pullback_along_sigma (C.if_then_pick k Y indexed_family_pullback_along_sigma) i hi)

end ideal_sheaf_smooth_resolution

end
