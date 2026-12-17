module

public import Proofs.prime_sum_integral
public import Proofs.sieve_density_frobenius

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def laplace_transform_fourier_analysis (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def correction_function (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def complex_group_autocorrelation (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, laplace_transform_fourier_analysis T (F (σ * τ)) z * laplace_transform_fourier_analysis T (F τ) (-z)

end spectral_character_approximation.fourier_analysis
