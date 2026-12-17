import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.digamma_series_sum
import Proofs.gamma_log_derivative_bound


namespace invariant_function_structure
namespace Core

open Complex

theorem digamma_series_convergence (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact gamma_log_derivative.digamma_series_hasSum z hz

theorem log_derivative_gamma_real_bound (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact gamma_log_derivative.log_deriv_gamma_real_bound σ t h₂ h₃

end Core
end invariant_function_structure
