import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem transcendental_from_valuation_extension : transcendental_from_extension := by
  intro hR hE hG hL L Ω F _ _ _ _ _ b hb z hz _
  obtain ⟨w₀, h₀⟩ := hR L Ω F b hb z hz
  obtain ⟨w, hw⟩ := hE Ω⟮z⟯ F w₀
  have h : valuation_subring_condition_Frame b w z := fun c =>
    ⟨(hw (algebraMap Ω _ c)).trans (h₀ c).1, (hw (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h₀ c).2⟩
  have g := hG L Ω F b hb w z h
  obtain ⟨n, v, frame_derivative_formula, hl⟩ := hL L Ω F b hb Ω⟮z⟯ _ g.1
  exact ⟨n, v, frame_derivative_formula, fun w' => (g.2.1 w').trans (hl w')⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
