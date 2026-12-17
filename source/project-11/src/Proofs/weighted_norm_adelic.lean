import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.seminorm_approximation_pairings

def weighted_norm_adelic_transcendence_setup (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

end multivariate_polynomial_homogeneous.seminorm_approximation_pairings
