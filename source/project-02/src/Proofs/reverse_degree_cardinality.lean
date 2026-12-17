import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem hypotheses_imply_reverse_degree_cardinality_inequality : hypotheses_for_reverse_degree_cardinality := by
  intro h_module_ext hL hP hG L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  have e : ∑ i, (2 * (genus_2 L (S.K i) : ℤ) - 2) = 2 * ∑ i, (genus_2 L (S.K i) : ℤ) - 2 * S.n := by
    simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  have lc := hL L Ω F b S V hb hV X B f
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨R, h0, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f β hT hβ
    have h3 := hG L Ω F b S V hb hV f R hT.full hR
    refine (lc β hT hβ).2 (not_lt.1 fun h => ?_)
    have := Finset.sum_lt_sum (fun γ hγ => (lc γ hT (hR.1 γ hγ)).1) ⟨β, h0, h⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    omega
  · obtain ⟨i⟩ := S.pos
    obtain ⟨P, hP', -⟩ := ((h_module_ext L Ω F b S V hb hV f hT.full).fibre 0).2 i
    obtain ⟨R, -, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f _ hT hP'
    have := Finset.sum_le_sum fun γ hγ => (lc γ hT (hR.1 γ hγ)).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    exact ⟨R, hR, by omega⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
