import Proofs.valuation_wronskian_bound_2
import Proofs.dvr_derivation_transcendence
set_option autoImplicit false

theorem derivation_approximation_framework.derivation_valuation_dvr.derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework := by
  intro k K _ _ _ _ _ σ _ _ z D teichmuller_rep_eval O h
  have := h.1
  exact (derivation_approximation_framework.derivation_valuation_dvr.combined_construction z D teichmuller_rep_eval.tb teichmuller_rep_eval.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
