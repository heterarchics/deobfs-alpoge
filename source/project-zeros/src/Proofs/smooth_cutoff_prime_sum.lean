module

public import Proofs.chebyshev_theta_integral
public import Proofs.exponential_integral_transform

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

noncomputable def smooth_cutoff_kernel (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def integrated_cutoff_function (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, smooth_cutoff_kernel u

def prime_sum_smooth_error_bound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def prime_sum_log_difference_bound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def specific_real_function_via_integral_transform : ℝ → ℝ :=
  exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] log_transformed_prime_integral

end additive_combinatorics_sieve
