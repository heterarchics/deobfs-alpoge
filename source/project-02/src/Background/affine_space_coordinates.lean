import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev affine_space (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev affine_space_projection (k : Type u) [Field k] (n : Type u) :
    affine_space k n ⟶ Spec (CommRingCat.of k) :=
  affine_space k n ↘ Spec (CommRingCat.of k)

def coordinate_function_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affine_space k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem coordinate_function_unfold {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affine_space k n) (i : n) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def extend_coordinates_left {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => coordinate_function_ideal_sheaf_smooth_resolution_2 f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem extend_coordinates_left_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) (a : Fin n) :
    extend_coordinates_left n m f (ULift.up (Sum.inl a)) = coordinate_function_ideal_sheaf_smooth_resolution_2 f (ULift.up a) := rfl

@[simp]
theorem extend_coordinates_left_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) (b : Fin m) :
    extend_coordinates_left n m f (ULift.up (Sum.inr b)) = 0 := rfl

def extend_coordinates_right {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => coordinate_function_ideal_sheaf_smooth_resolution_2 f (ULift.up b)) i.down

@[simp]
theorem affine_space_coord_inl_zero {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) (a : Fin n) :
    extend_coordinates_right n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem affine_space_coord_inr_eq_coord {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) (b : Fin m) :
    extend_coordinates_right n m f (ULift.up (Sum.inr b)) = coordinate_function_ideal_sheaf_smooth_resolution_2 f (ULift.up b) := rfl

end ideal_sheaf_smooth_resolution
