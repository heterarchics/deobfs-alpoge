module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_valuation_lifting_dual_space_heights
open NumberField
open scoped NNReal

def dual_transfer_property : Prop := dual_field_transfer → dual_subfield_closure → number_field_forall fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : ultrametric_data) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), dual_place_compatibility s v → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* dual_algebraic_closure_Q) (ψ' : K' →+* F),
      commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ proper_flat_pullback_cover_structure a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end dual_valuation_lifting_dual_space_heights
end bounded_height_framework_2.gaussian_theta_transformations.Dual
