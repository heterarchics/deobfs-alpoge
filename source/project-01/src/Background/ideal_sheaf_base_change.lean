import Mathlib
import Background.scheme_presheaf_morphism
import Background.affine_space_evaluation
import Background.affine_smooth_pullback
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_jacobian_3
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.closed_immersion_pullback
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_pullback_2
import Background.ideal_sheaf_construction
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem base_change_ideal_sheaf_data {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : ideal_sheaf_local_covering_condition k p A m H) :
    ideal_sheaf_local_covering_condition K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, p_j_eq_two_false⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have h_affine_open_4 : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_affine_open_4, hxU, ?_⟩
  rcases p_j_eq_two_false with ⟨hdisj, h_disjoint_2⟩ | ⟨n, c, j, hH, unitary_inverse_product⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [support_comap_preimage p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := comap_domain_eq_comap_resLE (pullback.fst p (Spec.map φ)) H U
      rw [h_disjoint_2, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.pullback_covering (base_change_pullback_square p φ), j, ?_, ?_⟩
    · refine ideal_sheaf_data_from_span h_affine_open_4
        (c.pullback_covering (base_change_pullback_square p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_affine_open_4⟩ le_rfl,
        c.ideal_sheaf_data_span hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [tale_chart_data.pullback_covering_eval_simp]
    · refine (cover_element_bounded_iff_section_in_scaled_ideal K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m h_affine_open_4
        (c.pullback_covering (base_change_pullback_square p φ)) j).mpr ?_
      rw [smooth_support_base_change p φ m A,
        Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (iterate_ideal_sheaf_op k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_affine_open_4⟩ le_rfl,
        tale_chart_data.pullback_covering_eval_simp]
      exact Ideal.mem_map_of_mem _ ((cover_element_bounded_iff_section_in_scaled_ideal k p A m hU c j).mp unitary_inverse_product)

namespace fiber_pullback_ideal_sheaf

private theorem base_change_ring_hom_ideal_sheaf (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : ideal_sheaf_local_covering_condition k p A m H) :
    ideal_sheaf_local_covering_condition L (pullback.snd p (spec_map_of_field_hom k L f))
      (A.comap (pullback.fst p (spec_map_of_field_hom k L f))) m
      (H.comap (pullback.fst p (spec_map_of_field_hom k L f))) := by
  revert hft
  rw [spec_map_of_field_hom_eq k L f]
  intro hft
  exact @base_change_ideal_sheaf_data k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem base_change_singleton_validity (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (h_regular_embedding_2 : tale_covering_condition p [H]) :
    tale_covering_condition (pullback.snd p (spec_map_of_field_hom k L f))
      [H.comap (pullback.fst p (spec_map_of_field_hom k L f))] := by
  rw [spec_map_of_field_hom_eq k L f]
  exact base_change_preserves_smoothness_list p (CommRingCat.ofHom f) [H] h_regular_embedding_2

theorem ideal_sheaf_pullback_preservation : ideal_sheaf_data_pullback_preservation.{u} := by
  intro S L instL h_measure_2 f hV hV' H hadm h_regular_embedding_2
  refine ⟨?_, ?_⟩
  · rw [S.base_change_morphism_eq L f, S.base_change_ideal_eq L f, S.base_change_mult_eq L f]
    intro h_intro_143
    exact @base_change_ring_hom_ideal_sheaf S.base L S.instField instL hV.charZero
      h_measure_2 S.scheme S.stratum_inclusion hV.smooth hV.locally_finite_type_13 f h_intro_143 S.ideal S.mult H
      (@hadm hV.locally_finite_type_13)
  · rw [S.base_change_morphism_eq L f]
    exact @base_change_singleton_validity S.base L S.instField instL S.scheme S.stratum_inclusion
      hV.smooth f H h_regular_embedding_2

end fiber_pullback_ideal_sheaf

end ideal_sheaf_smooth_resolution

end
