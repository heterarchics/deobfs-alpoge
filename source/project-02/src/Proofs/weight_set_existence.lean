import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem prop_implies_valuation_main_theorems : val_prop_3 := by
  intro ρ
  refine ⟨⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)ᵒᵈ), fun i j => ?_⟩,
    ⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)), fun i j => ?_⟩⟩
  · exact (Finsupp.Lex.single_lt_iff (α := (Fin ρ)ᵒᵈ)
      (a := OrderDual.toDual j) (b := OrderDual.toDual i)).trans OrderDual.toDual_lt_toDual
  · change toLex (Finsupp.single i 1) < toLex (Finsupp.single j 1) ↔ j < i
    exact Finsupp.Lex.single_lt_iff

end bounded_height_framework.scheme_height_bounds.integral_element_structure
