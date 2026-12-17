import Proofs.derivation_filtration
import Proofs.integer_combination_valuation
set_option autoImplicit false

namespace derivation_approximation_framework.integer_combination_valuation

theorem invert_coordinate : derivation_approximation_framework.valuation_ring_division_property := by
  intro F K _ _ _ _ _ κ _ _ z D teichmuller_rep_eval O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := combined_construction teichmuller_rep_eval.tb teichmuller_rep_eval.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end derivation_approximation_framework.integer_combination_valuation
