module
public import Proofs.weierstrass_p_lattice_3
import Proofs.weierstrass_addition_formula
import Proofs.weierstrass_p_derivatives_3
import Proofs.weierstrass_laurent_limits
import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem weierstrass_p_addition_formula (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (kernel_nonzero : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have bound_add_diophantine_approximation_bounds_7 := weierstrass_addition_formula_result weierstrass_p_main_result weierstrassP_main
    weierstrass_laar_limits_result L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at bound_add_diophantine_approximation_bounds_7
  rw [bound_add_diophantine_approximation_bounds_7, weierstrass_addition_slope, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  have hz2 := L.derivWeierstrassP_sq z hz
  have algebraic_integral_closure_valuation_characterization := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + algebraic_integral_closure_valuation_characterization)

end valuation_height_bounds_4.entropy_structure
