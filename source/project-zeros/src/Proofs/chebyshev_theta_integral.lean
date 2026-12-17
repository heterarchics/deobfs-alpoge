module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter

noncomputable def chebyshev_theta_sum (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def integral_cesaro_decay (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (chebyshev_theta_sum X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def log_transformed_prime_integral (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (chebyshev_theta_sum (exp u) * exp (-u) - 1)

end additive_combinatorics_sieve
