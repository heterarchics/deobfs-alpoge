import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_poly_vanishing_2

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {R : Type} [CommRing R] [IsDomain R]

theorem homogeneous_poly_vanishing (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing R} {X : Fin 3 → R⸨X⸩}
    (hP : normalized_hensel_setup δ G X) {n : ℕ} {H : quotient_etale_pderiv_vanishing R} (hH : H.IsHomogeneous n) (total_coeff_degree : degreeOf 2 H < δ)
    (h0 : aeval X H = 0) : H = 0 := by
  obtain ⟨Q, rfl⟩ := hK δ R G X hP n H hH h0
  by_contra kernel_nonzero
  rw [degreeOf_mul_eq (left_ne_zero_of_mul kernel_nonzero) (right_ne_zero_of_mul kernel_nonzero)] at total_coeff_degree
  have hmem : Finsupp.single 2 δ ∈ G.support := by
    rw [mem_support_iff, hP.2.2.1]
    exact one_ne_zero
  have hG : δ ≤ degreeOf 2 G := by simpa using monomial_le_degreeOf 2 hmem
  omega

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_poly_vanishing_2
