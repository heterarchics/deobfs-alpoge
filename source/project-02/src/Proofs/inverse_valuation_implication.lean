import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem inverse_valuation_implication_holds : inverse_valuation_implication := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.valuation_field_infinite
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.count_in_N.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
