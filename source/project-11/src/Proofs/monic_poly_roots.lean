import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

section

noncomputable section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.monic_poly_root_bounds
open Polynomial

theorem monic_poly_eq_of_coeffs_eq {p q : ℚ[X]} (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree)
    (h : ∀ i < p.natDegree, p.coeff i = q.coeff i) : p = q := by
  ext i
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · exact h i hi
  · rw [hp.coeff_natDegree, hd, hq.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]

theorem root_count_le_degree_monic_poly_root_bounds (p : ℚ[X]) : (p.aroots ℂ).toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.monic_poly_root_bounds

end

end
