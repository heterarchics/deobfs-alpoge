import Proofs.valuation_transcendence_2
import Proofs.valuation_factorization_norm
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_factorization_norm
theorem sym : transcendence_main_conjectures.factorization_decomposition := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := rank_bound_induction hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end transcendence_main_conjectures.valuation_factorization_norm
