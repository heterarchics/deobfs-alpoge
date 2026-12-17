import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.constant_rank_morphism
import Background.smooth_factorization
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.smooth_invariant_properties
import Background.closed_immersion_extend
import Background.filtration_morphism_pullback
import Background.flat_morphism_reindex
import Background.smooth_base_change_finite_type
import Background.smooth_resolution_exists
import Background.closed_immersion_resolution
import Background.closed_immersion_schemes
import Background.ideal_sheaf_localization
import Background.ideal_sheaf_construction
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private def affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    affine_space k M ≅ affine_space k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def fin_sum_equiv_ideal_sheaf_smooth_resolution (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem affine_space_locally_of_finite_type (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (affine_space_projection k N) := by
  unfold affine_space_projection
  infer_instance

private theorem affine_space_quasi_compact (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (affine_space_projection k N) := by
  unfold affine_space_projection
  infer_instance

private theorem affine_space_irreducible_ideal_sheaf_smooth_resolution_2 (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(affine_space k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem is_iso_implies_flat {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem tow_indep_ideal_choice (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : gen_generic_preservation I)
    (left_kernel_of_one_minus_eps : gen_generic_preservation J) (E F : List X.IdealSheafData) (hE : tale_covering_condition q E)
    (hF : tale_covering_condition q F) (hIJ : I = J) (hEF : E = F) :
    (polynomial_data_structure k X q I hI E hE).toblowup_sequence = (polynomial_data_structure k X q J left_kernel_of_one_minus_eps F hF).toblowup_sequence := by
  subst hIJ
  subst hEF
  rfl

theorem affine_space_smooth_ideal_sheaf_smooth_resolution_3 (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin (n + m)))) :=
    aeval_homogeneous_scaling_span_integrality_transcendence k (n + m)
  have h : AffineSpace.reindex (fin_sum_equiv_ideal_sheaf_smooth_resolution n m) (Spec (CommRingCat.of k)) ≫
      affine_space_projection k (ULift.{u, 0} (Fin (n + m))) =
      affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [affine_space_projection]
  have : CategoryTheory.IsIso (AffineSpace.reindex (fin_sum_equiv_ideal_sheaf_smooth_resolution n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (fin_sum_equiv_ideal_sheaf_smooth_resolution n m).symm (Spec (CommRingCat.of k)),
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 k (fin_sum_equiv_ideal_sheaf_smooth_resolution n m)).hom_inv_id,
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 k (fin_sum_equiv_ideal_sheaf_smooth_resolution n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (fin_sum_equiv_ideal_sheaf_smooth_resolution n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem divisor_invariant_under_iso (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (hw : property_holds_for_all_data polynomial_data_structure) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : smooth_closed_immersion_data k Y p)
    (Φ : D.ambient_affine_space ≅ D'.ambient_affine_space) (hΦ : Φ.hom ≫ D'.ambient_structure_morphism = D.ambient_structure_morphism)
    (h_next_component : D.emb ≫ Φ.hom = D'.emb) :
    (extract_morphism_from_property polynomial_data_structure hw k Y p D).filtration_isomorphic (extract_morphism_from_property polynomial_data_structure hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := is_iso_implies_flat Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← h_next_component, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have is_pullback_3 : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have existence_of_differentiable_determinant_function : D'.emb.ker = D.emb.ker.comap Φ.inv := pullback_ker_comap_eq is_pullback_3
  have h_phi_p : Φ.inv ≫ D.ambient_structure_morphism = D'.ambient_structure_morphism := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : gen_generic_preservation (D.emb.ker.comap Φ.inv) := by
    rw [← existence_of_differentiable_determinant_function]
    exact D'.gen_preservation_2
  have h_alg_kernel := hAlg.inductive_step_bound k D.ambient_affine_space D.ambient_structure_morphism D.emb.ker
    D.gen_preservation_2 ([] : List D.ambient_affine_space.IdealSheafData) D.tale_covering_cond
    D'.ambient_affine_space D'.ambient_structure_morphism Φ.inv h_phi_p hI' D'.tale_covering_cond
  have hseq : (polynomial_data_structure k D'.ambient_affine_space D'.ambient_structure_morphism D'.emb.ker D'.gen_preservation_2
        ([] : List D'.ambient_affine_space.IdealSheafData) D'.tale_covering_cond).toblowup_sequence =
      (polynomial_data_structure k D'.ambient_affine_space D'.ambient_structure_morphism (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.ambient_affine_space.IdealSheafData))
        D'.tale_covering_cond).toblowup_sequence :=
    tow_indep_ideal_choice polynomial_data_structure k D'.ambient_affine_space D'.ambient_structure_morphism _ _ _ _ _ _ _ _ existence_of_differentiable_determinant_function rfl
  have stratification_lift_2 : stratification_lift Φ.inv (D'.extend_data_with_ambient polynomial_data_structure).chain_from_embedding
      (D.extend_data_with_ambient polynomial_data_structure).chain_from_embedding := by
    rw [smooth_closed_immersion_data.convert_field_preserved, smooth_closed_immersion_data.convert_field_preserved, hseq]
    exact h_alg_kernel
  have h_is_pullback_2 : IsPullback (𝟙 Y) (D'.extend_data_with_ambient polynomial_data_structure).emb (D.extend_data_with_ambient polynomial_data_structure).emb Φ.inv :=
    is_pullback_3
  have h_is_iso_3 : CategoryTheory.IsIso
      (show (D'.extend_data_with_ambient polynomial_data_structure).ambient_affine_space ⟶ (D.extend_data_with_ambient polynomial_data_structure).ambient_affine_space from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have flat_instance_4 : AlgebraicGeometry.Flat
      (show (D'.extend_data_with_ambient polynomial_data_structure).ambient_affine_space ⟶ (D.extend_data_with_ambient polynomial_data_structure).ambient_affine_space from Φ.inv) :=
    is_iso_implies_flat _ h_is_iso_3
  have hres : stratification_lift (𝟙 Y) (extract_morphism_from_property polynomial_data_structure hw k Y p D')
      (extract_morphism_from_property polynomial_data_structure hw k Y p D) :=
    flat_morphism_data.morphism_exists
      (mk_morphism_from_pullback_data (D.extend_data_with_ambient polynomial_data_structure) (D'.extend_data_with_ambient polynomial_data_structure) Φ.inv (𝟙 Y)
        h_is_pullback_2 stratification_lift_2) (hw k Y p D) (hw k Y p D')
  exact (chain_step_from_relation _ _ hres
    (resolution_construction polynomial_data_structure hw k Y p D)).symm

def closed_immersion_property_transfer : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    smooth_restriction_kernel_properties q τ c → constant_rank_condition q τ c

def base_case_property_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (affine_space_incl_left k n m) m ∧
      smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (affine_space_incl_right k n m) n

theorem divisor_invariant_main (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (hw : property_holds_for_all_data polynomial_data_structure) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hcmp : affine_closed_immersion_compatibility.{u}) (h_complement_codiscrete : closed_immersion_property_transfer.{u})
    (h_linear_map_2 : base_case_property_ideal_sheaf_smooth_resolution.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : smooth_closed_immersion_data k Y p)
    (P : closed_immersion_data D) (P' : closed_immersion_data D') :
    (extract_morphism_from_property polynomial_data_structure hw k Y p D).filtration_isomorphic (extract_morphism_from_property polynomial_data_structure hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) :=
    aeval_homogeneous_scaling_span_integrality_transcendence k P.dim
  have smooth_affine_space : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) :=
    aeval_homogeneous_scaling_span_integrality_transcendence k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    affine_space_smooth_ideal_sheaf_smooth_resolution_3 aeval_homogeneous_scaling_span_integrality_transcendence k P.dim P'.dim
  have := affine_space_locally_of_finite_type k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_locally_of_finite_type k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_locally_of_finite_type k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_space_quasi_compact k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_quasi_compact k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_quasi_compact k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_space_irreducible_ideal_sheaf_smooth_resolution_2 k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_irreducible_ideal_sheaf_smooth_resolution_2 k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_irreducible_ideal_sheaf_smooth_resolution_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have closed_immersion_incl : AlgebraicGeometry.IsClosedImmersion (affine_space_incl_left k P.dim P'.dim) :=
    incl_left_is_closed_immersion k P.dim P'.dim
  have closed_immersion_4 : AlgebraicGeometry.IsClosedImmersion (affine_space_incl_right k P.dim P'.dim) :=
    incl_right_is_closed_immersion k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have h_gen_generic_preserve : gen_generic_preservation (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    ker_closed_immersion_comp D.emb P.toAffine D.gen_preservation_2
  have h_gen_generic_preserve_2 : gen_generic_preservation (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    ker_closed_immersion_comp D'.emb P'.toAffine D'.gen_preservation_2
  have h_stage_result : tale_covering_condition (affine_space_projection k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (affine_space k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    smooth_global_condition (affine_space_projection k (ULift.{u, 0} (Fin P.dim)))
  have tale_covering_cond_2 : tale_covering_condition (affine_space_projection k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (affine_space k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    smooth_global_condition (affine_space_projection k (ULift.{u, 0} (Fin P'.dim)))
  have h_covering_condition_2 : tale_covering_condition (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    smooth_global_condition (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have constant_rank_cond : constant_rank_condition (affine_space_projection k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.dim_2 :=
    h_complement_codiscrete k D.ambient_affine_space (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.dim_2
      P.closed_imm_data
  have h_const_rank_condition : constant_rank_condition (affine_space_projection k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.dim_2 :=
    h_complement_codiscrete k D'.ambient_affine_space (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.dim_2
      P'.closed_imm_data
  have h_ker_quotient_ring : gen_generic_preservation
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ affine_space_incl_left k P.dim P'.dim)) :=
    ker_closed_immersion_comp (D.emb ≫ P.toAffine) (affine_space_incl_left k P.dim P'.dim) h_gen_generic_preserve
  have gen_generic_preserve : gen_generic_preservation
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ affine_space_incl_right k P.dim P'.dim)) :=
    ker_closed_immersion_comp (D'.emb ≫ P'.toAffine) (affine_space_incl_right k P.dim P'.dim) h_gen_generic_preserve_2
  have h_rank_cond : constant_rank_condition
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_left k P.dim P'.dim) P'.dim :=
    h_complement_codiscrete k (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_left k P.dim P'.dim) P'.dim (h_linear_map_2 k P.dim P'.dim).1
  have h_const_rank_2 : constant_rank_condition
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_right k P.dim P'.dim) P.dim :=
    h_complement_codiscrete k (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_right k P.dim P'.dim) P.dim (h_linear_map_2 k P.dim P'.dim).2
  have h_closed_immersion_2 : AlgebraicGeometry.IsClosedImmersion
      (show (D.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
            (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.to_affine_comp_eq
            h_gen_generic_preserve h_stage_result).ambient_affine_space ⟶
          affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        affine_space_incl_left k P.dim P'.dim) :=
    incl_left_is_closed_immersion k P.dim P'.dim
  have is_closed_immersion : AlgebraicGeometry.IsClosedImmersion
      (show (D'.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
            (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.to_affine_comp_eq
            h_gen_generic_preserve_2 tale_covering_cond_2).ambient_affine_space ⟶
          affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        affine_space_incl_right k P.dim P'.dim) :=
    incl_right_is_closed_immersion k P.dim P'.dim
  have e1 := D.reduced_scheme_extension_preserves_measure polynomial_data_structure hAlg hw
    (affine_space k (ULift.{u, 0} (Fin P.dim)))
    (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.to_affine_comp_eq h_gen_generic_preserve h_stage_result
    P.dim_2 P.one_le_dim_2 constant_rank_cond
  have e2 := (D.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.to_affine_comp_eq h_gen_generic_preserve
      h_stage_result).reduced_scheme_extension_preserves_measure polynomial_data_structure hAlg hw
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_left k P.dim P'.dim) (incl_left_comp_proj k P.dim P'.dim) h_ker_quotient_ring h_covering_condition_2
      P'.dim P'.dim_ge_one h_rank_cond
  have h_finrank_sum_eq := D'.reduced_scheme_extension_preserves_measure polynomial_data_structure hAlg hw
    (affine_space k (ULift.{u, 0} (Fin P'.dim)))
    (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.to_affine_comp_eq h_gen_generic_preserve_2
    tale_covering_cond_2 P'.dim_2 P'.one_le_dim_2 h_const_rank_condition
  have finrank_dual_sum := (D'.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.to_affine_comp_eq h_gen_generic_preserve_2
      tale_covering_cond_2).reduced_scheme_extension_preserves_measure polynomial_data_structure hAlg hw
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_space_incl_right k P.dim P'.dim) (incl_right_comp_proj k P.dim P'.dim) gen_generic_preserve h_covering_condition_2
      P.dim P.dim_ge_one h_const_rank_2
  have hc1 : (D.emb ≫ P.toAffine) ≫ affine_space_projection k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.to_affine_comp_eq, D.comp_eq]
  have norm_inv_two_complex_le_one : (D'.emb ≫ P'.toAffine) ≫ affine_space_projection k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.to_affine_comp_eq, D'.comp_eq]
  obtain ⟨Φ, prop_2, field_element_property⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 norm_inv_two_complex_le_one
  have h_emb_comp_eq : (D.emb ≫ P.toAffine) ≫ affine_space_incl_left k P.dim P'.dim =
      AffineSpace.homOfVector p (extend_coordinates_left P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    factor_through_projection_n_eq_hom_of_vector P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have composition_eq : (D'.emb ≫ P'.toAffine) ≫ affine_space_incl_right k P.dim P'.dim =
      AffineSpace.homOfVector p (extend_coordinates_right P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    factor_through_projection_m_eq_hom_of_vector P.dim P'.dim p (D'.emb ≫ P'.toAffine) norm_inv_two_complex_le_one
  have hfin : ((D.emb ≫ P.toAffine) ≫ affine_space_incl_left k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ affine_space_incl_right k P.dim P'.dim := by
    rw [h_emb_comp_eq, composition_eq]
    exact field_element_property
  have eval_rename_sum_inr_eq_aeval_map := divisor_invariant_under_iso polynomial_data_structure hAlg hw k Y p
    ((D.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
        (affine_space_projection k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.to_affine_comp_eq h_gen_generic_preserve
        h_stage_result).extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affine_space_incl_left k P.dim P'.dim) (incl_left_comp_proj k P.dim P'.dim) h_ker_quotient_ring h_covering_condition_2)
    ((D'.extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
        (affine_space_projection k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.to_affine_comp_eq h_gen_generic_preserve_2
        tale_covering_cond_2).extend_closed_immersion_data (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affine_space_projection k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affine_space_incl_right k P.dim P'.dim) (incl_right_comp_proj k P.dim P'.dim) gen_generic_preserve h_covering_condition_2)
    Φ prop_2 hfin
  exact e1.trans (e2.trans (eval_rename_sum_inr_eq_aeval_map.trans (h_finrank_sum_eq.trans finrank_dual_sum).symm))

theorem divisor_invariant_functorial (polynomial_data_structure : smooth_ideal_sheaf_data_family.{u}) (hAlg : ideal_sheaf_construction_axioms polynomial_data_structure)
    (hw : property_holds_for_all_data polynomial_data_structure) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hcmp : affine_closed_immersion_compatibility.{u}) (h_complement_codiscrete : closed_immersion_property_transfer.{u})
    (h_linear_map_2 : base_case_property_ideal_sheaf_smooth_resolution.{u}) :
    (extract_morphism_from_property polynomial_data_structure hw).resolution_property_def := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact divisor_invariant_main polynomial_data_structure hAlg hw aeval_homogeneous_scaling_span_integrality_transcendence hcmp h_complement_codiscrete h_linear_map_2 k Y p D D' P P'

end ideal_sheaf_smooth_resolution

end
