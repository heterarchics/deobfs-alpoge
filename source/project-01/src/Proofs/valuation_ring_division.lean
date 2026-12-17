import Proofs.derivation_filtration
import Proofs.integer_combination_valuation
set_option autoImplicit false

namespace derivation_approximation_framework.integer_combination_valuation

theorem fin2_decompose : derivation_approximation_framework.local_analytic_covering := by
  intro F K _ _ _ _ _ κ _ _ z D G_composition O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := index_type_constructor G_composition.tb G_composition.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end derivation_approximation_framework.integer_combination_valuation
