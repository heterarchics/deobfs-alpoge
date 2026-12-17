import Mathlib
import Background.affine_space_coordinates
import Background.affine_space_sum_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def affine_space_hom_of_vector_extension (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem affine_space_hom_of_vector_extension_unfold (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    affine_space_hom_of_vector_extension k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem affine_space_extension_compatibility (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    affine_space_hom_of_vector_extension k M n q F D ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [affine_space_hom_of_vector_extension]

theorem affine_space_extension_preserves_left_coordinates (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_hom_of_vector_extension k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [affine_space_hom_of_vector_extension]

theorem affine_space_extension_new_coordinates (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_hom_of_vector_extension k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [affine_space_hom_of_vector_extension]

def smooth_local_embedding_statement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    (analytic_apply_shift : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth analytic_apply_shift]
    [LocallyOfFiniteType analytic_apply_shift] [QuasiCompact analytic_apply_shift]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ analytic_apply_shift = ideal_comap_inl →
    ∀ (M : ℕ) (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ affine_space_projection k (ULift.{u, 0} (Fin M)) = analytic_apply_shift →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ ideal_comap_inl = indexed_family_pullback_along_sigma →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_admissibility_2 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_admissibility_2 ∧ LocallyOfFiniteType h_admissibility_2 ∧ QuasiCompact h_admissibility_2 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ analytic_apply_shift = h_admissibility_2 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ affine_space_reindex_inl k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inl k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (affine_space_hom_of_vector_extension k M n q F
                    ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end ideal_sheaf_smooth_resolution

end
