import Mathlib
import Background.pushforward_ideal_filtration
import Background.constant_rank_morphism
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def make_triple_mult_one (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : torsion_data.{u} :=
  torsion_data.mk k X p I 1 E

@[simp] theorem make_triple_mult_one_base_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).base = k := rfl

@[simp] theorem make_triple_mult_one_scheme_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).scheme = X := rfl

@[simp] theorem make_triple_mult_one_morphism_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).stratum_inclusion = p := rfl

@[simp] theorem make_triple_mult_one_ideal_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).ideal = I := rfl

@[simp] theorem make_triple_mult_one_mult_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).mult = 1 := rfl

@[simp] theorem make_triple_mult_one_boundary_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).boundary = E := rfl

@[simp] theorem make_triple_mult_one_dim_eq (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (make_triple_mult_one k X p I E).dim = scheme_dim X := rfl

theorem make_triple_mult_one_pullback (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (make_triple_mult_one k X p I E).pullback_structure Y q h
      = make_triple_mult_one k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem make_triple_mult_one_noetherian (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    (make_triple_mult_one k X p I E).good_hypotheses where
  charZero := inferInstanceAs (CharZero k)
  locally_finite_type_13 := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  generic_preservation_2 := hI
  one_le_mult := le_refl 1
  quasi_compact_hyp := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  tale_covering_3 := hE

def minimal_support_prop : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace borel_2

def apply_tower_construction (B : borel_2.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : tower_with_ideal_data p I 1 E :=
  (B.borel_next (scheme_dim X)).borel_condition (make_triple_mult_one k X p I E)

theorem apply_tower_construction_unfold (B : borel_2.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.apply_tower_construction k X p I E
      = (B.borel_next (scheme_dim X)).borel_condition (make_triple_mult_one k X p I E) := rfl

end borel_2

def closed_immersion_pushforward_compatibility (B : borel_2.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → constant_rank_condition p' j c →
    ∀ (I : X.IdealSheafData), gen_generic_preservation I →
      gen_generic_preservation (pushforward_ideal j I) →
      tale_covering_condition p ([] : List X.IdealSheafData) →
      tale_covering_condition p' ([] : List X'.IdealSheafData) →
      filtration_descends_along_closed_immersion j (B.apply_tower_construction k X p I []).toblowup_sequence
        (B.apply_tower_construction k X' p' (pushforward_ideal j I) []).toblowup_sequence

namespace borel_2

private theorem pushforward_factors_through_truncation (B : borel_2.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : scheme_dim X ≤ N) :
    (B.apply_tower_construction k X p I E).toblowup_sequence
      = ((B.borel_next N).borel_condition (make_triple_mult_one k X p I E)).toblowup_sequence := by
  have hs : (B.borel_next (scheme_dim X)).borel_condition (make_triple_mult_one k X p I E)
      = (B.borel_next N).borel_condition (make_triple_mult_one k X p I E) :=
    (B.lower_map_structure_stabilizes h (make_triple_mult_one k X p I E)
      (le_of_eq (make_triple_mult_one_dim_eq k X p I E))).symm
  exact congrArg (fun s : (make_triple_mult_one k X p I E).ultrafilter_limit_homomorphism => s.toblowup_sequence) hs

theorem pushforward_satisfies (B : borel_2.{u}) (delta_bound_hypothesis : minimal_support_prop.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (h_covering_9 : tale_covering_condition p E) :
    maximality_condition_ideal_sheaf_smooth_resolution (B.apply_tower_construction k X p I E) := by
  intro i hi J left_kernel_of_one_minus_eps
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth
      (((B.apply_tower_construction k X p I E).center i).subschemeι ≫ (B.apply_tower_construction k X p I E).composed_projection i) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact (B.apply_tower_construction k X p I E).boundary_chart_smooth_morphism i hi
  exact delta_bound_hypothesis k ((B.apply_tower_construction k X p I E).blowup_sequence_term i) ((B.apply_tower_construction k X p I E).composed_projection i)
    ((B.apply_tower_construction k X p I E).center i) J left_kernel_of_one_minus_eps

def pushforward_with_witness (B : borel_2.{u}) (delta_bound_hypothesis : minimal_support_prop.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) : tower_resolution_data p I E :=
  (B.apply_tower_construction k X p I E).to_ideal_sheaf_data (B.pushforward_satisfies delta_bound_hypothesis k X p I hI E hE)

def pushforward_bundle (B : borel_2.{u}) (delta_bound_hypothesis : minimal_support_prop.{u}) :
    smooth_ideal_sheaf_data_family.{u} :=
  fun k integrable_fderiv_smul h_analytic_3 X p ism analytic_local_inverse_homogeneous_map_transfer_and_scaling local_inv_transfer I hI E hE =>
    @pushforward_with_witness B delta_bound_hypothesis k integrable_fderiv_smul h_analytic_3 X p ism analytic_local_inverse_homogeneous_map_transfer_and_scaling local_inv_transfer I hI E hE

theorem pushforward_bundle_to_eq (B : borel_2.{u}) (delta_bound_hypothesis : minimal_support_prop.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    (B.pushforward_bundle delta_bound_hypothesis k X p I hI E hE).toblowup_sequence
      = (B.apply_tower_construction k X p I E).toblowup_sequence :=
  tower_with_ideal_data.lift_preserves_chain (B.apply_tower_construction k X p I E)
    (B.pushforward_satisfies delta_bound_hypothesis k X p I hI E hE)

theorem pushforward_bundle_eq (B : borel_2.{u}) (delta_bound_hypothesis : minimal_support_prop.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    (B.pushforward_bundle delta_bound_hypothesis k X p I hI E hE).terminal_ideal
      = (B.apply_tower_construction k X p I E).terminal_ideal :=
  tower_with_ideal_data.lift_preserves_field (B.apply_tower_construction k X p I E)
    (B.pushforward_satisfies delta_bound_hypothesis k X p I hI E hE)

private theorem pushforward_smooth_base_change (B : borel_2.{u}) (hB : B.tower_axioms)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : gen_generic_preservation (I.comap φ))
    (h_k_exists_2 : tale_covering_condition p' (E.map fun D => D.comap φ)) :
    stratification_lift φ
      (B.apply_tower_construction k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toblowup_sequence
      (B.apply_tower_construction k X p I E).toblowup_sequence := by
  have hV := make_triple_mult_one_noetherian k X p I hI E hE
  have hV' := make_triple_mult_one_noetherian k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_k_exists_2
  have gauss_theta_witness : (make_triple_mult_one k X p I E).dim ≤ max (scheme_dim X) (scheme_dim X') :=
    le_max_left _ _
  have h_diag : (make_triple_mult_one k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (scheme_dim X) (scheme_dim X') := le_max_right _ _
  rw [B.pushforward_factors_through_truncation k X p I E (le_max_left (scheme_dim X) (scheme_dim X')),
    B.pushforward_factors_through_truncation k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (scheme_dim X) (scheme_dim X'))]
  exact @tower_induction_hypothesis.boundary_step_smooth_base_change
    (fun d => d ≤ max (scheme_dim X) (scheme_dim X'))
    ((B.borel_next (max (scheme_dim X) (scheme_dim X'))).borel_condition)
    ((B.borel_next (max (scheme_dim X) (scheme_dim X'))).h_uniform_family)
    (B.lower_map_retraction_pair hB (max (scheme_dim X) (scheme_dim X')))
    (make_triple_mult_one k X p I E) hV gauss_theta_witness X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' h_diag

private theorem pushforward_surjective_smooth_base_change (B : borel_2.{u}) (hB : B.tower_axioms)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : gen_generic_preservation (I.comap φ))
    (h_k_exists_2 : tale_covering_condition p' (E.map fun D => D.comap φ)) :
    morphism_respects_complexes φ
      (B.apply_tower_construction k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toblowup_sequence
      (B.apply_tower_construction k X p I E).toblowup_sequence := by
  have hV := make_triple_mult_one_noetherian k X p I hI E hE
  have hV' := make_triple_mult_one_noetherian k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_k_exists_2
  have gauss_theta_witness : (make_triple_mult_one k X p I E).dim ≤ max (scheme_dim X) (scheme_dim X') :=
    le_max_left _ _
  have h_diag : (make_triple_mult_one k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (scheme_dim X) (scheme_dim X') := le_max_right _ _
  rw [B.pushforward_factors_through_truncation k X p I E (le_max_left (scheme_dim X) (scheme_dim X')),
    B.pushforward_factors_through_truncation k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (scheme_dim X) (scheme_dim X'))]
  exact @tower_induction_hypothesis.tower_induction_smooth_surjective
    (fun d => d ≤ max (scheme_dim X) (scheme_dim X'))
    ((B.borel_next (max (scheme_dim X) (scheme_dim X'))).borel_condition)
    ((B.borel_next (max (scheme_dim X) (scheme_dim X'))).h_uniform_family)
    (B.lower_map_retraction_pair hB (max (scheme_dim X) (scheme_dim X')))
    (make_triple_mult_one k X p I E) hV gauss_theta_witness X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' h_diag

private theorem pushforward_field_extension_base_change (B : borel_2.{u}) (hB : B.tower_axioms)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    (hI' : gen_generic_preservation
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))))
    (h_k_exists_2 : tale_covering_condition (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))) :
    stratification_lift (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))
      (B.apply_tower_construction K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).toblowup_sequence
      (B.apply_tower_construction k X p I E).toblowup_sequence := by
  have hV := make_triple_mult_one_noetherian k X p I hI E hE
  have hV' := make_triple_mult_one_noetherian K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
    (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2
  have gauss_theta_witness : (make_triple_mult_one k X p I E).dim
      ≤ max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_left _ _
  have h_diag : (make_triple_mult_one K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).dim
      ≤ max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_right _ _
  rw [B.pushforward_factors_through_truncation k X p I E
      (le_max_left (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f)))),
    B.pushforward_factors_through_truncation K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (le_max_right (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))]
  exact (B.lower_map_retraction_pair hB
      (max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))).base_change_tower_inclusion
    (make_triple_mult_one k X p I E) hV gauss_theta_witness K f hV' h_diag

private theorem pushforward_field_extension_surjective (B : borel_2.{u}) (hB : B.tower_axioms)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    (hI' : gen_generic_preservation
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))))
    (h_k_exists_2 : tale_covering_condition (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))) :
    morphism_respects_complexes (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))
      (B.apply_tower_construction K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).toblowup_sequence
      (B.apply_tower_construction k X p I E).toblowup_sequence := by
  have hV := make_triple_mult_one_noetherian k X p I hI E hE
  have hV' := make_triple_mult_one_noetherian K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
    (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2
  have gauss_theta_witness : (make_triple_mult_one k X p I E).dim
      ≤ max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_left _ _
  have h_diag : (make_triple_mult_one K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).dim
      ≤ max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_right _ _
  rw [B.pushforward_factors_through_truncation k X p I E
      (le_max_left (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f)))),
    B.pushforward_factors_through_truncation K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (le_max_right (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))]
  exact (B.lower_map_retraction_pair hB
      (max (scheme_dim X)
        (scheme_dim (CategoryTheory.Limits.pullback p
          (spec_map_of_field_hom k K f))))).base_change_tower_strong_inclusion
    (make_triple_mult_one k X p I E) hV gauss_theta_witness K f hV' h_diag

private theorem pushforward_is_top (B : borel_2.{u}) (hB : B.tower_axioms)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : gen_generic_preservation I)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    (B.apply_tower_construction k X p I E).terminal_ideal = ⊤ := by
  have hV := make_triple_mult_one_noetherian k X p I hI E hE
  have hP : (make_triple_mult_one k X p I E).dim ≤ scheme_dim X := le_refl _
  have hres : tower_with_ideal_data.terminal_ideal_is_top (B.apply_tower_construction k X p I E) :=
    (B.lower_map_retraction_pair hB (scheme_dim X)).ideal_sheaf_construction_has_property (make_triple_mult_one k X p I E) hV hP
  have h1 : ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set (B.apply_tower_construction k X p I E).terminal_ideal 1 = ∅ :=
    (tower_with_ideal_data.terminal_ideal_is_top_iff (B.apply_tower_construction k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set (B.apply_tower_construction k X p I E).terminal_ideal 1 :=
    (ideal_sheaf_vanishing_one_iff_support (B.apply_tower_construction k X p I E).terminal_ideal x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem pushforward_bundle_satisfies_pushforward_law (B : borel_2.{u}) (hB : B.tower_axioms)
    (delta_bound_hypothesis : minimal_support_prop.{u}) (h_next_component : closed_immersion_pushforward_compatibility.{u} B) :
    ideal_sheaf_construction_axioms (B.pushforward_bundle delta_bound_hypothesis) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ h_nonneg c hc hcc I hI hIX h_intro_110 h_eval_ne_prob
    rw [B.pushforward_bundle_to_eq delta_bound_hypothesis k S pS I hI [] h_intro_110,
      B.pushforward_bundle_to_eq delta_bound_hypothesis k X p (pushforward_ideal j I) hIX [] h_eval_ne_prob]
    exact h_next_component k S X pS p j h_nonneg c hc hcc I hI hIX h_intro_110 h_eval_ne_prob
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_k_exists_2
    rw [B.pushforward_bundle_to_eq delta_bound_hypothesis K
        (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2,
      B.pushforward_bundle_to_eq delta_bound_hypothesis k X p I hI E hE]
    exact B.pushforward_field_extension_base_change hB k X p I hI E hE K f hI' h_k_exists_2
  inductive_step_5 := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_k_exists_2
    rw [B.pushforward_bundle_to_eq delta_bound_hypothesis K
        (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) h_k_exists_2,
      B.pushforward_bundle_to_eq delta_bound_hypothesis k X p I hI E hE]
    exact B.pushforward_field_extension_surjective hB k X p I hI E hE K f hI' h_k_exists_2
  ideal_sheaf_axiom := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.pushforward_bundle_eq delta_bound_hypothesis k X p I hI E hE]
    exact B.pushforward_is_top hB k X p I hI E hE
  inductive_step_bound := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' h_k_exists_2
    rw [B.pushforward_bundle_to_eq delta_bound_hypothesis k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_k_exists_2,
      B.pushforward_bundle_to_eq delta_bound_hypothesis k X p I hI E hE]
    exact B.pushforward_smooth_base_change hB k X p I hI E hE X' p' φ hφ hI' h_k_exists_2
  h_inductive_step_4 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' h_k_exists_2
    rw [B.pushforward_bundle_to_eq delta_bound_hypothesis k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_k_exists_2,
      B.pushforward_bundle_to_eq delta_bound_hypothesis k X p I hI E hE]
    exact B.pushforward_surjective_smooth_base_change hB k X p I hI E hE X' p' φ hφ hI' h_k_exists_2

end borel_2

end ideal_sheaf_smooth_resolution
