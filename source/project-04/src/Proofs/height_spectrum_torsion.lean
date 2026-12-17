module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField

theorem height_one_spectrum_positive_j_invariant_torsion_3 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < ramification_index_of_height_one (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end valuation_height_bounds_4.entropy_structure
