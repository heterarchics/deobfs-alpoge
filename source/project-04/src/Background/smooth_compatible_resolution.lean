import Mathlib
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_compatibility_property (R : stratification_class.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → stratification_lift φ (R k X' f') (R k X f)

def existence_of_compatible_functor : Prop :=
  ∃ R : stratification_class.{u},
    resolution_axiom_A R ∧ smooth_compatibility_property R ∧ resolution_axiom_C R

theorem smooth_compat_implies
    {R : stratification_class.{u}} (h : smooth_compatibility_property R) :
    resolution_axiom_B R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem existence_implies_main_result
    (h : existence_of_compatible_functor.{u}) :
    resolution_exists.{u} := by
  obtain ⟨R, hres, aeval_homogeneous_scaling_span_integrality_transcendence, subfield_membership_2⟩ := h
  exact ⟨R, hres, smooth_compat_implies aeval_homogeneous_scaling_span_integrality_transcendence, subfield_membership_2⟩

end ideal_sheaf_smooth_resolution

end
