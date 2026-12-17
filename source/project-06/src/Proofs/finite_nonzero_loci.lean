module
public import Proofs.height_one_weighted_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem finite_nonzero_loci_in_height_one_spectrum {L : Type} [Field L] [NumberField L] (x : L) :
    {v : HeightOneSpectrum (𝓞 L) | valuation_log_at v x ≠ 0}.Finite := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp [valuation_log_at]
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v boolean_component_weight
  simp only [Set.mem_ofPred_eq] at boolean_component_weight
  have h1 : v.valuation L x ≠ 1 := by
    intro h
    apply boolean_component_weight
    simp [valuation_log_at, h]
  have h0 : v.valuation L x ≠ 0 := by simpa using hx
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    change 1 < v.valuation L x⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩
  · left
    exact h

end valuation_height_bounds_3
