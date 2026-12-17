import Mathlib

universe u

open AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem affine_space_over_field_is_jacobson (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  JacobsonSpace.of_isClosedEmbedding
    (Scheme.homeoOfIso (AffineSpace.SpecIso n (CommRingCat.of k))).isClosedEmbedding

instance affine_space_over_field_jacobson_instance (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  affine_space_over_field_is_jacobson k n

end ideal_sheaf_smooth_resolution
