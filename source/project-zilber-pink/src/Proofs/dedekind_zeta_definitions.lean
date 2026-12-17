import Mathlib
import Proofs.hecke_character_lseries
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def truncated_log_prime_counting_function (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def partial_euler_product (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def completed_dedekind_zeta (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  spectrum_fiber_properties.dedekind_zeta_function hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def dedekind_zeta_slope_at_zero (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (completed_dedekind_zeta hFE K) 0

end extended_scheme_height_properties

end invariant_function_structure
