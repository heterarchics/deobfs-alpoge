import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework_2.height_bound_framework
open MvPolynomial NumberField IsDedekindDomain

namespace valuation_max_shift_identity

variable {F : Type} [Field F] [NumberField F]

theorem valuation_subadditive_natural_multiple (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem valuation_max_identity (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (valuation_subadditive_natural_multiple v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := valuation_subadditive_natural_multiple v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end valuation_max_shift_identity

open valuation_max_shift_identity in
theorem polynomial_substitution_implies_evaluation_height_invariance : valuation_max_shift_identity := by
  intro hS F _ _ q G j x y
  have complex_sign_to_zmod2 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold height_sum_def
  simp only [complex_sign_to_zmod2, valuation_max_identity]

end bounded_height_framework_2.height_bound_framework
