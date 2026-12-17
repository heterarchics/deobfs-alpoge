module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace number_field_height_valuation_bounds

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

noncomputable def valuation_log_at (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def sum_abs_norms_div_degree (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def good_reduction_set (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (valuation_log_at v j = 1 ∨ valuation_log_at v j = 2 ∨ valuation_log_at v (j - 1728) = 1)}

def bounded_valuation_set (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -valuation_log_at v j ∧ -valuation_log_at v j < M}

def height_bound_property_number_field_height_valuation_bounds (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * normalized_varying_places_height x + c

end number_field_height_valuation_bounds
