module
public import Mathlib

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

def integral_components_preserved_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (S : Subalgebra k A),
    (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
    ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

def integrally_closed_from_unit_graded : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) → (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A

def integrally_closed_and_components_integral : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) →
    (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A ∧ ∀ S : Subalgebra k A,
      (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
        ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

theorem combine_integral_closure_results (h₁ : integral_components_preserved_integral_closure_weighted_homogeneous_3)
    (h₂ : integrally_closed_from_unit_graded) : integrally_closed_and_components_integral := by
  intro k A _ _ _ _ _ 𝒜 _ hu h1
  exact ⟨h₂ k A 𝒜 hu h1, fun S hS => h₁ k A 𝒜 S hS⟩

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
