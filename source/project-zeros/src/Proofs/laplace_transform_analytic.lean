module

public import Proofs.laplace_integrability_2

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology
open additive_combinatorics_sieve.laplace_transform_analyticity

theorem laplace_transform_analytic {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (laplace_transform_differentiable hint).analyticOnNhd (half_plane_is_open_laplace_transform_analyticity σ₀)

end additive_combinatorics_sieve
