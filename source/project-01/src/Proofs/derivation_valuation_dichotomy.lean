import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_derivation_transcendence
set_option autoImplicit false

theorem derivation_approximation_framework.derivation_valuation_dvr.div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework := by
  intro k K _ _ _ _ _ σ _ _ z D G_composition O h
  have := h.1
  exact (derivation_approximation_framework.derivation_valuation_dvr.index_type_constructor z D G_composition.tb G_composition.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
