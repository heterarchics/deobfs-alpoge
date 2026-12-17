module
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independent_family_pair_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem independent_family_pair {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, saturation_set → Γ γ) (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : proper_analytic_action_data (pair_height_add (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := independent_family_measure.equiv_preserves_valid_config hX e
  exact independent_family_measure.joint_valid_implies_component_valid (E' := fun o => (e fun γ => X γ o).2) h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independent_family_pair_2
