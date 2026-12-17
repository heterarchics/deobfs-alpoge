module
public import Mathlib

@[expose] public section

namespace valuation_weight_filtration
variable {σ R : Type*} [CommSemiring R]

theorem cusp_form_constant_term_zero (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem mvpoly_coeff_congr (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end valuation_weight_filtration
