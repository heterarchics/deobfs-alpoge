import Mathlib
import Background.affine_space_coordinates
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_restriction_kernel_properties {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ affine_space_projection k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      ideal_sheaf_data_restrict t.ker U = (coordinate_ideal_sheaf_data k c Finset.univ).comap q

theorem smooth_factorization_iff {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    smooth_restriction_kernel_properties s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ affine_space_projection k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          ideal_sheaf_data_restrict t.ker U = (coordinate_ideal_sheaf_data k c Finset.univ).comap q :=
  Iff.rfl

end ideal_sheaf_smooth_resolution

end
