import Proofs.power_series_valuation
import Proofs.differential_order_condition
import Proofs.jacobian_wronskian_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module reduction_valuation_roth
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem valuation_subring_power_series_existence (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* integer_matrix_properties ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, bounded_by_m O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → bounded_by_m O N (T g) 1) ∧
        1 ≤ O.valuation (linearized_coefficient_matrix fun a => T (x a / x c)).det ^ j * O.valuation (normalized_jacobian_ratio D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  monomial_basis_wronskian_transcendence.valuation_subring_power_series_existence hy hD S₀ hS N j hj x hx

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
