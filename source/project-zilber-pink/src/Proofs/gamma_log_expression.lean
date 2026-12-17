import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure
namespace Core

open Complex

noncomputable def core_log_gamma_expression (m a b : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (m : ℂ) * (1 / s + 1 / (s - 1)) + (Real.log Q : ℂ) / 2 + (a : ℂ) * logDeriv Gammaℝ s +
    (b : ℂ) * logDeriv Gammaℝ (s + 1)

def core_conditions (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) : Prop :=
  Differentiable ℂ F ∧
  (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
  (∀ s : ℂ, F s = 0 → s.re = 1 / 2) ∧
  1 ≤ Q ∧
  (∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
  ∀ s : ℂ, 1 < s.re → logDeriv F s = core_log_gamma_expression m a b Q s - LSeries c s

def functional_equation_symmetry (P : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, ‖P (1 - (starRingEnd ℂ) s)‖ = ‖P s‖

end Core
end invariant_function_structure
