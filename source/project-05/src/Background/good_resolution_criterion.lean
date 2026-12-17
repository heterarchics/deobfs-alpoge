import Mathlib
import Background.normalized_blowup_sequence
import Background.smooth_compatible_resolution

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def is_good_resolution (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : blowup_sequence X) : Prop :=
  AlgebraicGeometry.Smooth (s.top_stratum_inclusion ≫ f) ∧
  AlgebraicGeometry.IsProper s.top_stratum_inclusion ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.top_stratum_inclusion f.smoothLocus) ∧
  Dense (s.top_stratum_inclusion.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.strata_in_set ((singular_locus_closed f : TopologicalSpace.Closeds X) : Set X) ∧
  is_regular_embedding (vanishing_ideal_pullback s.top_stratum_inclusion (singular_locus_closed f))

theorem good_resolution_iff (R : stratification_class.{u}) :
    resolution_axiom_A R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        is_good_resolution k X f (R k X f) :=
  Iff.rfl

end ideal_sheaf_smooth_resolution

end
