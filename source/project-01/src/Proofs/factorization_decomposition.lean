import Proofs.valuation_transcendence
import Proofs.valuation_factorization_norm
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_factorization_norm
theorem sym : transcendence_main_conjectures.approx_symmetry := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := from_avg hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end transcendence_main_conjectures.valuation_factorization_norm
