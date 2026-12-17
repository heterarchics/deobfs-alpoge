import Mathlib
import Background.going_down_krull_dim
import Background.irreducible_component_topology

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

def smooth_implies_disjoint_components : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem smooth_implies_disjoint_components_proof : smooth_implies_disjoint_components.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ kernel_nonzero
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact kernel_nonzero
    (irreducible_components_meet_is_equal X
      (fun y => smooth_map_stalk_domain p y) h₁ h₂ hx₁ hx₂)

end ideal_sheaf_smooth_resolution
