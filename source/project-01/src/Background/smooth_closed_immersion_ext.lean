import Mathlib
import Background.affine_space_coordinates
import Background.smooth_factorization

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def smooth_closed_immersion_extension_prop : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth analytic_apply_shift]
    [LocallyOfFiniteType analytic_apply_shift] [QuasiCompact analytic_apply_shift]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ analytic_apply_shift = ideal_comap_inl →
    ∀ (M c : ℕ) (ρ : A ⟶ affine_space k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ affine_space_projection k (ULift.{u} (Fin M)) = analytic_apply_shift →
      smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ ideal_comap_inl = indexed_family_pullback_along_sigma →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_admissibility_3 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_admissibility_3 ∧ LocallyOfFiniteType h_admissibility_3 ∧ QuasiCompact h_admissibility_3 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ analytic_apply_shift = h_admissibility_3 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ affine_space k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ affine_space_projection k (ULift.{u} (Fin (M + N))) = h_admissibility_3 ∧
                smooth_restriction_kernel_properties
                  (affine_space_projection k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end ideal_sheaf_smooth_resolution

end
