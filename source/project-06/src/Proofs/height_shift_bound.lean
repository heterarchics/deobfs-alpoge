module
public import Proofs.modular_invariant_axioms
import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem height_bound_shift_by_1728 {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h_1728_ne_zero : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, ht_int_eq_log_max]
    norm_num
  have nonvanishing_log_representation : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := height_sub_triangle_ineq x 1728
    _ = ht x + Real.log 3456 := by rw [h_1728_ne_zero, add_assoc, nonvanishing_log_representation]

end valuation_height_bounds_3
