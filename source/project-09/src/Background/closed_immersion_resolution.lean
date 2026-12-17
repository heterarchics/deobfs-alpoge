import Mathlib
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_base_change_finite_type

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure closed_immersion_data {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : smooth_closed_immersion_data k Y p) where
  dim_2 : ℕ
  dim : ℕ
  toAffine : G.ambient_affine_space ⟶ affine_space k (ULift.{u} (Fin dim))
  one_le_dim_2 : 1 ≤ dim_2
  dim_ge_one : 1 ≤ dim
  is_closed_immersion_6 : AlgebraicGeometry.IsClosedImmersion toAffine
  to_affine_comp_eq : toAffine ≫ affine_space_projection k (ULift.{u} (Fin dim)) = G.ambient_structure_morphism
  closed_imm_data :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u} (Fin dim))) toAffine dim_2

namespace closed_immersion_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : smooth_closed_immersion_data k Y p}

instance closed_immersion_instance (P : closed_immersion_data G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.is_closed_immersion_6

end closed_immersion_data

def resolution_algorithm_type.resolution_property_def (R : resolution_algorithm_type.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : smooth_closed_immersion_data k Y p),
    closed_immersion_data D → closed_immersion_data D' →
    (R k Y p D).filtration_isomorphic (R k Y p D')

end ideal_sheaf_smooth_resolution

end
