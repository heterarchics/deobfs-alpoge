import Proofs.mordell_weil_height_scheme

namespace bounded_height_framework.scheme_height_bounds

open NumberField IsDedekindDomain

def exists_height_one_spectrum_counterexample : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  exists_bounded_formally_smooth_model C (l.valuation ℚ).valuationSubring 1 ∧ ¬exists_bounded_formally_smooth_model C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.has_smooth_proper_model (l.valuation ℚ).valuationSubring

end bounded_height_framework.scheme_height_bounds
