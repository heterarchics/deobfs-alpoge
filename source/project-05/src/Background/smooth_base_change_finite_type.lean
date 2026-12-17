import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.base_change_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem base_change_locally_of_finite_type {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_field_extension k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem base_change_quasi_compact {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_field_extension k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem base_change_smooth {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (base_change_projection_to_SpecK p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (spec_field_extension k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure smooth_closed_immersion_data (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  ambient_affine_space : Scheme.{u}
  ambient_structure_morphism : ambient_affine_space ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ ambient_affine_space
  ambient_affine : AlgebraicGeometry.IsAffine ambient_affine_space
  ambient_smooth : AlgebraicGeometry.Smooth ambient_structure_morphism
  ambient_locally_finite_type : AlgebraicGeometry.LocallyOfFiniteType ambient_structure_morphism
  h_quasi_compact_19 : AlgebraicGeometry.QuasiCompact ambient_structure_morphism
  is_closed_immersion_2 : AlgebraicGeometry.IsClosedImmersion emb
  gen_preservation_2 : gen_generic_preservation emb.ker
  comp_eq : emb ≫ ambient_structure_morphism = p
  tale_covering_cond : tale_covering_condition ambient_structure_morphism ([] : List ambient_affine_space.IdealSheafData)

namespace smooth_closed_immersion_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance nash_blowing_up_is_affine (D : smooth_closed_immersion_data k Y p) :
    AlgebraicGeometry.IsAffine D.ambient_affine_space := D.ambient_affine

instance nash_blowing_up_smooth (D : smooth_closed_immersion_data k Y p) :
    AlgebraicGeometry.Smooth D.ambient_structure_morphism := D.ambient_smooth

instance nash_blowing_up_locally_finite_type (D : smooth_closed_immersion_data k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.ambient_structure_morphism :=
  D.ambient_locally_finite_type

instance nash_blowing_up_quasi_compact (D : smooth_closed_immersion_data k Y p) :
    AlgebraicGeometry.QuasiCompact D.ambient_structure_morphism := D.h_quasi_compact_19

instance smooth_closed_data_closed_immersion_instance (D : smooth_closed_immersion_data k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.is_closed_immersion_2

end smooth_closed_immersion_data

def mk_smooth_closed_immersion_data {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (existence_of_differentiable_determinant_function : gen_generic_preservation e.ker) (hcomp : e ≫ q = p)
    (h_regular_embedding_2 : tale_covering_condition q ([] : List A.IdealSheafData)) :
    smooth_closed_immersion_data k Y p where
  ambient_affine_space := A
  ambient_structure_morphism := q
  emb := e
  ambient_affine := inferInstance
  ambient_smooth := inferInstance
  ambient_locally_finite_type := inferInstance
  h_quasi_compact_19 := inferInstance
  is_closed_immersion_2 := inferInstance
  gen_preservation_2 := existence_of_differentiable_determinant_function
  comp_eq := hcomp
  tale_covering_cond := h_regular_embedding_2

namespace smooth_closed_immersion_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem smooth_closed_data_base_change_commute (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (base_change_projection_to_X p K ≫ D.emb) ≫ D.ambient_structure_morphism =
      base_change_projection_to_SpecK p K ≫ spec_field_extension k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def smooth_closed_data_base_change_morphism (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K] [Algebra k K] :
    base_change_along_field_ext p K ⟶ base_change_along_field_ext D.ambient_structure_morphism K :=
  pullback.lift (base_change_projection_to_X p K ≫ D.emb) (base_change_projection_to_SpecK p K)
    (smooth_closed_data_base_change_commute D K)

@[simp]
theorem divisor_emb_comp_eq (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.smooth_closed_data_base_change_morphism K ≫ base_change_projection_to_X D.ambient_structure_morphism K = base_change_projection_to_X p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem divisor_comp_eq_open (D : smooth_closed_immersion_data k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.smooth_closed_data_base_change_morphism K ≫ base_change_projection_to_SpecK D.ambient_structure_morphism K = base_change_projection_to_SpecK p K :=
  pullback.lift_snd _ _ _

theorem divisor_is_pullback (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.smooth_closed_data_base_change_morphism K) (base_change_projection_to_X p K) (base_change_projection_to_X D.ambient_structure_morphism K)
      D.emb := by
  have h_det_norm_lower_bound : IsPullback (D.smooth_closed_data_base_change_morphism K ≫ base_change_projection_to_SpecK D.ambient_structure_morphism K)
      (base_change_projection_to_X p K) (spec_field_extension k K) (D.emb ≫ D.ambient_structure_morphism) := by
    rw [divisor_comp_eq_open D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (spec_field_extension k K)).flip
  exact IsPullback.of_right h_det_norm_lower_bound (divisor_emb_comp_eq D K)
    (IsPullback.of_hasPullback D.ambient_structure_morphism (spec_field_extension k K)).flip

theorem divisor_emb_is_closed_immersion (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.smooth_closed_data_base_change_morphism K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (divisor_is_pullback D K).flip D.is_closed_immersion_2

instance divisor_emb_closed_immersion_instance (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.smooth_closed_data_base_change_morphism K) :=
  divisor_emb_is_closed_immersion D K

theorem divisor_source_is_affine (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (base_change_along_field_ext D.ambient_structure_morphism K) :=
  base_change_preserves_affine D.ambient_structure_morphism K

theorem divisor_open_immersion_smooth (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
  base_change_smooth D.ambient_structure_morphism K

theorem divisor_open_immersion_locally_of_finite_type (D : smooth_closed_immersion_data k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
  base_change_locally_of_finite_type D.ambient_structure_morphism K

theorem divisor_open_immersion_quasi_compact (D : smooth_closed_immersion_data k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK D.ambient_structure_morphism K) :=
  base_change_quasi_compact D.ambient_structure_morphism K

def divisor_extend_base_field (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (D.smooth_closed_data_base_change_morphism K).ker)
    (h_regular_embedding_2 : tale_covering_condition (base_change_projection_to_SpecK D.ambient_structure_morphism K)
      ([] : List (base_change_along_field_ext D.ambient_structure_morphism K).IdealSheafData)) :
    smooth_closed_immersion_data K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K) where
  ambient_affine_space := base_change_along_field_ext D.ambient_structure_morphism K
  ambient_structure_morphism := base_change_projection_to_SpecK D.ambient_structure_morphism K
  emb := D.smooth_closed_data_base_change_morphism K
  ambient_affine := divisor_source_is_affine D K
  ambient_smooth := divisor_open_immersion_smooth D K
  ambient_locally_finite_type := divisor_open_immersion_locally_of_finite_type D K
  h_quasi_compact_19 := divisor_open_immersion_quasi_compact D K
  is_closed_immersion_2 := divisor_emb_is_closed_immersion D K
  gen_preservation_2 := existence_of_differentiable_determinant_function
  comp_eq := divisor_comp_eq_open D K
  tale_covering_cond := h_regular_embedding_2

end smooth_closed_immersion_data

abbrev resolution_algorithm_type : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], smooth_closed_immersion_data k Y p → blowup_sequence Y

abbrev divisor_data_constructor_type : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], smooth_closed_immersion_data k Y p

def resolution_algorithm_type.resolution_from_algorithm_and_constructor (R : resolution_algorithm_type.{u}) (S : divisor_data_constructor_type.{u}) :
    smooth_invariant_family_universe.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem resolution_algorithm_type.resolution_from_algorithm_and_constructor_apply (R : resolution_algorithm_type.{u}) (S : divisor_data_constructor_type.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.resolution_from_algorithm_and_constructor S k Y p = R k Y p (S k Y p) := rfl

def resolution_algorithm_type.resolution_centers_nontrivial (R : resolution_algorithm_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : smooth_closed_immersion_data k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def resolution_algorithm_type.resolution_compatible_with_morphisms (R : resolution_algorithm_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : smooth_closed_immersion_data k Y p) (D' : smooth_closed_immersion_data k Y' p')
    (φ : D'.ambient_affine_space ⟶ D.ambient_affine_space) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.ambient_structure_morphism = D'.ambient_structure_morphism →
    IsPullback D'.emb ψ φ D.emb →
    stratification_lift ψ (R k Y' p' D') (R k Y p D)

def resolution_algorithm_type.base_change_descent_property (R : resolution_algorithm_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : smooth_closed_immersion_data k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (base_change_along_field_ext p K)]
    (existence_of_differentiable_determinant_function : gen_generic_preservation (D.smooth_closed_data_base_change_morphism K).ker)
    (h_regular_embedding_2 : tale_covering_condition (base_change_projection_to_SpecK D.ambient_structure_morphism K)
      ([] : List (base_change_along_field_ext D.ambient_structure_morphism K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (base_change_along_field_ext p K) := base_change_preserves_affine p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_to_SpecK p K) :=
      base_change_locally_of_finite_type p K
    haveI : AlgebraicGeometry.QuasiCompact (base_change_projection_to_SpecK p K) :=
      base_change_quasi_compact p K
    morphism_respects_complexes (base_change_projection_to_X p K)
      (R K (base_change_along_field_ext p K) (base_change_projection_to_SpecK p K) (D.divisor_extend_base_field K existence_of_differentiable_determinant_function h_regular_embedding_2))
      (R k Y p D)

end ideal_sheaf_smooth_resolution

end
