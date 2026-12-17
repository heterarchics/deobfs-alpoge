module
public import Proofs.derivation_basis_conjecture_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open KaehlerDifferential

private def adjoin_inclusion_gaussian_theta_transformations {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma adjoin_range_of_adjoin_inclusion_is_top {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (adjoin_inclusion_gaussian_theta_transformations (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma algebraic_independent_preserved_by_adjoin_inclusion {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (adjoin_inclusion_gaussian_theta_transformations (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem derivation_basis_conjecture_package_gaussian_theta_transformations_2 : derivation_basis_conjecture_package_gaussian_theta_transformations_3 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (adjoin_inclusion_gaussian_theta_transformations x)
    (algebraic_independent_preserved_by_adjoin_inclusion hB.1) (adjoin_range_of_adjoin_inclusion_is_top x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (adjoin_inclusion_gaussian_theta_transformations x) hE.1 hE.2

end bounded_height_framework_2.gaussian_theta_transformations
