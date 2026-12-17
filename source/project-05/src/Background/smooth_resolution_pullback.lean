import Mathlib
import Background.filtration_nontrivial_index
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.filtration_morphism_pullback
import Background.flat_morphism_reindex
import Background.smooth_base_change_finite_type
import Background.base_change_pullback
import Background.center_pullback_lift
import Background.ideal_sheaf_localization
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem tow_indep_ideal_choice (A : smooth_ideal_sheaf_data_family.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : gen_generic_preservation I) (left_kernel_of_one_minus_eps : gen_generic_preservation J)
    (E : List X.IdealSheafData) (hE h_k_exists : tale_covering_condition p E) :
    (A k X p I hI E hE).toblowup_sequence = (A k X p J left_kernel_of_one_minus_eps E h_k_exists).toblowup_sequence := by
  subst hIJ
  rfl

private theorem relation_respects_equality_ideal_sheaf_smooth_resolution_2 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : blowup_sequence X'} {t : blowup_sequence X} (h : s1 = s2) (H : stratification_lift φ s1 t) :
    stratification_lift φ s2 t := by
  subst h
  exact H

theorem relation_preserved_under_smooth_pullback
    (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : smooth_closed_immersion_data k Y p) (D' : smooth_closed_immersion_data k Y' p')
    (φ : D'.ambient_affine_space ⟶ D.ambient_affine_space) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambient_structure_morphism = D'.ambient_structure_morphism)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    stratification_lift ψ (extract_morphism_from_property A hw k Y' p' D')
      (extract_morphism_from_property A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have existence_of_differentiable_determinant_function : D'.emb.ker = D.emb.ker.comap φ :=
    pullback_ker_comap_eq hsq.flip
  have hI' : gen_generic_preservation (D.emb.ker.comap φ) := existence_of_differentiable_determinant_function ▸ D'.gen_preservation_2
  have h_k_exists : tale_covering_condition D'.ambient_structure_morphism
      (List.map (fun Z => Z.comap φ) ([] : List D.ambient_affine_space.IdealSheafData)) := D'.tale_covering_cond
  have h0 := hA.inductive_step_bound k D.ambient_affine_space D.ambient_structure_morphism D.emb.ker
      D.gen_preservation_2 [] D.tale_covering_cond D'.ambient_affine_space D'.ambient_structure_morphism φ hφ hI' h_k_exists
  have hpb : stratification_lift φ (D'.extend_data_with_ambient A).chain_from_embedding (D.extend_data_with_ambient A).chain_from_embedding := by
    rw [smooth_closed_immersion_data.convert_field_preserved, smooth_closed_immersion_data.convert_field_preserved]
    exact relation_respects_equality_ideal_sheaf_smooth_resolution_2
      (tow_indep_ideal_choice A k D'.ambient_affine_space D'.ambient_structure_morphism
        (D.emb.ker.comap φ) D'.emb.ker existence_of_differentiable_determinant_function.symm hI' _ [] h_k_exists _) h0
  have flat_instance_2 : AlgebraicGeometry.Flat
      (show (D'.extend_data_with_ambient A).ambient_affine_space ⟶ (D.extend_data_with_ambient A).ambient_affine_space from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [extracted_morphism_computation, extracted_morphism_computation]
  exact (mk_morphism_from_pullback_data (D.extend_data_with_ambient A) (D'.extend_data_with_ambient A) φ ψ
    hsq.flip hpb).morphism_exists _ _

theorem construction_satisfies_property
    (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A) :
    resolution_algorithm_type.resolution_compatible_with_morphisms (extract_morphism_from_property A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact relation_preserved_under_smooth_pullback A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem base_change_is_affine
    (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (base_change_along_field_ext p K)]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (D.smooth_closed_data_base_change_morphism K).ker)
    (h_regular_embedding_2 : tale_covering_condition (base_change_projection_to_SpecK D.ambient_structure_morphism K)
      ([] : List (base_change_along_field_ext D.ambient_structure_morphism K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (base_change_along_field_ext p K) := base_change_preserves_affine p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK p K) :=
      base_change_locally_of_finite_type p K
    haveI : AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK p K) :=
      base_change_quasi_compact p K
    morphism_respects_complexes (base_change_projection_to_X p K)
      (extract_morphism_from_property A hw K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K)
        (D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2))
      (extract_morphism_from_property A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (base_change_along_field_ext p K) := base_change_preserves_affine p K
  have : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK p K) :=
    base_change_locally_of_finite_type p K
  have : AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK p K) :=
    base_change_quasi_compact p K
  have : AlgebraicGeometry.IsAffine (base_change_along_field_ext D.ambient_structure_morphism K) :=
    smooth_closed_immersion_data.divisor_source_is_affine D K
  have : AlgebraicGeometry.Smooth (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
    smooth_closed_immersion_data.divisor_open_immersion_smooth D K
  have : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
    smooth_closed_immersion_data.divisor_open_immersion_locally_of_finite_type D K
  have : AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
    smooth_closed_immersion_data.divisor_open_immersion_quasi_compact D K
  have : AlgebraicGeometry.Flat (base_change_projection_to_X D.ambient_structure_morphism K) := inferInstance
  have : AlgebraicGeometry.Surjective (base_change_projection_to_X p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.smooth_closed_data_base_change_morphism K) := inferInstance
  show morphism_respects_complexes (base_change_projection_to_X p K)
      (extract_morphism_from_property A hw K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K)
        (D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2))
      (extract_morphism_from_property A hw k Y p D)
  have smooth_ker : (D.smooth_closed_data_base_change_morphism K).ker
      = D.emb.ker.comap (base_change_projection_to_X D.ambient_structure_morphism K) :=
    pullback_ker_comap_eq (D.divisor_is_pullback K).flip
  have hI' : gen_generic_preservation (D.emb.ker.comap (base_change_projection_to_X D.ambient_structure_morphism K)) :=
    smooth_ker ▸ existence_of_differentiable_determinant_function
  have h_k_exists : tale_covering_condition (base_change_projection_to_SpecK D.ambient_structure_morphism K)
      (List.map (fun Z => Z.comap (base_change_projection_to_X D.ambient_structure_morphism K))
        ([] : List D.ambient_affine_space.IdealSheafData)) := h_regular_embedding_2
  have h0 := hA.base_change k D.ambient_affine_space D.ambient_structure_morphism D.emb.ker D.gen_preservation_2
      [] D.tale_covering_cond K (algebraMap k K) hI' h_k_exists
  have hpb : stratification_lift (base_change_projection_to_X D.ambient_structure_morphism K)
      ((D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient A).chain_from_embedding
      (D.extend_data_with_ambient A).chain_from_embedding := by
    rw [smooth_closed_immersion_data.convert_field_preserved, smooth_closed_immersion_data.convert_field_preserved]
    exact relation_respects_equality_ideal_sheaf_smooth_resolution_2
      (tow_indep_ideal_choice A K (base_change_along_field_ext D.ambient_structure_morphism K)
        (base_change_projection_to_SpecK D.ambient_structure_morphism K)
        (D.emb.ker.comap (base_change_projection_to_X D.ambient_structure_morphism K)) (D.smooth_closed_data_base_change_morphism K).ker
        smooth_ker.symm hI' _ [] h_k_exists _) h0
  have flat_instance_2 : AlgebraicGeometry.Flat
      (show ((D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient A).ambient_affine_space ⟶
          (D.extend_data_with_ambient A).ambient_affine_space from base_change_projection_to_X D.ambient_structure_morphism K) :=
    (inferInstance : AlgebraicGeometry.Flat (base_change_projection_to_X D.ambient_structure_morphism K))
  rw [extracted_morphism_computation, extracted_morphism_computation]
  refine stratification_lift.lift_implies_equivalence_under_surjective ?_ ?_
  · exact (mk_morphism_from_pullback_data (D.extend_data_with_ambient A)
      ((D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2).extend_data_with_ambient A) (base_change_projection_to_X D.ambient_structure_morphism K)
      (base_change_projection_to_X p K) (D.divisor_is_pullback K).flip hpb).morphism_exists _ _
  · intro i hi
    exact blowup_sequence.reindex_center_ne_top ((D.extend_data_with_ambient A).mk_tower_structure _) hi

theorem construction_satisfies_property_2
    (A : smooth_ideal_sheaf_data_family.{u}) (hA : ideal_sheaf_construction_axioms A) (hw : property_holds_for_all_data A) :
    resolution_algorithm_type.base_change_descent_property (extract_morphism_from_property A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ existence_of_differentiable_determinant_function h_regular_embedding_2
  exact base_change_is_affine A hA hw k Y p D K existence_of_differentiable_determinant_function h_regular_embedding_2

end ideal_sheaf_smooth_resolution
