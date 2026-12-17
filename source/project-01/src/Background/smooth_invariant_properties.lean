import Mathlib
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def affine_closed_immersion_into_affine_line : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ affine_space k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ gen_generic_preservation e.ker ∧
        e ≫ affine_space_projection k (ULift.{u} (Fin n)) = p

def affine_space_smooth_property : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    tale_covering_condition (affine_space_projection k (ULift.{u} (Fin n)))
      ([] : List (affine_space k (ULift.{u} (Fin n))).IdealSheafData)

def affine_space_smooth_ideal_sheaf_smooth_resolution_4 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin n)))

def affine_closed_immersion_compatibility : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ affine_space k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ affine_space k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ affine_space_projection k (ULift.{u} (Fin n)) = p →
    e₂ ≫ affine_space_projection k (ULift.{u} (Fin m)) = p →
    ∃ Φ : affine_space k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            affine_space k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) =
          affine_space_projection k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (extend_coordinates_left n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (extend_coordinates_right n m e₂)

abbrev smooth_invariant_family_universe : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], blowup_sequence Y

def smooth_invariant_open_immersion_property (R : smooth_invariant_family_universe.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType analytic_shift_preservation] [AlgebraicGeometry.QuasiCompact analytic_shift_preservation]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ indexed_family_pullback_along_sigma = analytic_shift_preservation → stratification_lift φ (R k V analytic_shift_preservation) (R k Y indexed_family_pullback_along_sigma)

def smooth_invariant_etale_surjective_property (R : smooth_invariant_family_universe.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) (w_is : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType w_is] [AlgebraicGeometry.QuasiCompact w_is]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ indexed_family_pullback_along_sigma = w_is → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    morphism_respects_complexes φ (R k W w_is) (R k Y indexed_family_pullback_along_sigma)

def base_change_descent_property (R : smooth_invariant_family_universe.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (map_graded_complex p K)]
    [AlgebraicGeometry.IsAffine (map_graded_complex p K)],
    morphism_respects_complexes (base_change_projection_to_X p K)
      (R K (map_graded_complex p K) (base_change_projection_to_SpecK p K)) (R k Y p)

def smooth_invariant_etale_local (R : smooth_invariant_family_universe.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : blowup_sequence Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → morphism_respects_complexes φ (R k W q) B

def smooth_invariant_admits_centers (R : smooth_invariant_family_universe.{u}) : Prop :=
  smooth_invariant_etale_surjective_property R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : blowup_sequence Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ smooth_invariant_etale_local R k Y p B

def smooth_invariant_unique (R : smooth_invariant_family_universe.{u}) : Prop :=
  smooth_invariant_open_immersion_property R → base_change_descent_property R →
  ∀ F : stratification_class.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      smooth_invariant_etale_local R k X f (F k X f)) →
    resolution_axiom_C F

end ideal_sheaf_smooth_resolution
