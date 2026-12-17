module
public import Proofs.theta_series_gaussian_bound
public import Proofs.security_parameter_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane valuation_height_bounds_4

private theorem prime_at_least_100 {p : ℕ} (hp : security_parameter_bound ≤ p) : 100 ≤ p := by
  have h := height_security_bounds.two_pow_200_le_p hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem secondary_proposition_chain_result : secondary_proposition_chain := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (prime_at_least_100 hp) hτ,
    fun h => hW p c τ (height_security_bounds.two_pow_200_le_p hp) hτ h⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
