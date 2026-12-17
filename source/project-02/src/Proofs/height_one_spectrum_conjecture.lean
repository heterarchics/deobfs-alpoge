import Proofs.scheme_height_counting

namespace bounded_height_framework.scheme_height_bounds

open NumberField IsDedekindDomain

def conjecture_height_one_spectrum_property : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧
  scheme_height_bound_property C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬exists_bounded_formally_smooth_model C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.has_smooth_proper_model (l.valuation ℚ).valuationSubring

end bounded_height_framework.scheme_height_bounds
