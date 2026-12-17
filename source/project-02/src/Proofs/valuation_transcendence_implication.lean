import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem opaque_valuation_ring_implication : valuation_ring_implication_a := by
  intro hG hE L Ω F _ _ _ _ _ b hb z ι _ v i _ hl
  have g := hG L Ω F b hb (v i) z ((hl _).2 ⟨i, rfl⟩)
  exact hE L Ω F b hb Ω⟮z⟯ ι v _ g.1 fun w => (g.2.1 w).symm.trans (hl w)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
