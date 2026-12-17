import Mathlib
import Background.algebra_presentation_quotient

universe u

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution

namespace submersive_presentation_2

section Dimension

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite ι] [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

theorem dimension_preserved_under_construction :
    (submersive_presentation hsurj P).dimension = P.dimension := by
  have hu : Nat.card Unit = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_unit]
  have h1 : Nat.card (Unit ⊕ ι) = Nat.card ι + 1 := by
    rw [Nat.card_sum, hu]
    omega
  have h2 : Nat.card (Unit ⊕ σ) = Nat.card σ + 1 := by
    rw [Nat.card_sum, hu]
    omega
  show Nat.card (Unit ⊕ ι) - Nat.card (Unit ⊕ σ) = Nat.card ι - Nat.card σ
  rw [h1, h2]
  omega

theorem exists_submersive_presentation_same_dimension
    [Algebra S B] [IsScalarTower S R B] :
    ∃ Q : Algebra.SubmersivePresentation S (localization_away_jacobian_submersive_presentation hsurj P) (Unit ⊕ ι) (Unit ⊕ σ),
      Q.dimension = P.dimension :=
  ⟨submersive_presentation hsurj P, dimension_preserved_under_construction hsurj P⟩

end Dimension

end submersive_presentation_2

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem standard_smooth_base_change (r : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension r R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmoothOfRelativeDimension r S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  have hinst : Algebra.IsStandardSmoothOfRelativeDimension r R B := ‹_›
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := hinst.out
  have : Finite ι := hι
  have : Finite σ := hσ
  refine ⟨submersive_presentation_2.localization_away_jacobian_submersive_presentation hsurj P, inferInstance, inferInstance,
    submersive_presentation_2.jacobian_alg_hom hsurj P, ?_,
    submersive_presentation_2.jacobian_alg_hom_surjective hsurj P,
    submersive_presentation_2.tensor_jacobian_alg_equiv hsurj P,
    submersive_presentation_2.tensor_jacobian_alg_equiv_on_one_tensor hsurj P⟩
  exact ⟨⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance,
    submersive_presentation_2.submersive_presentation hsurj P,
    (submersive_presentation_2.dimension_preserved_under_construction hsurj P).trans hdim⟩⟩

end Statement

end ideal_sheaf_smooth_resolution
