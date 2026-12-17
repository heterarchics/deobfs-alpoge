module
public import Mathlib

@[expose] public section

namespace valuation_weight_filtration
variable {σ R : Type*} [CommSemiring R]

theorem poly_radius_coeff_zero (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl
theorem coeff_congr_x (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) :
    P.coeff a = Q.coeff a :=
  h ▸ rfl
end valuation_weight_filtration
