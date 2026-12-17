import Proofs.pow_two_ineq_bounds

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2

def liouville_bound_exponent (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

theorem liouville_irrationality_measure (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : liouville_bound_exponent f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  explicit_upper_bound_exists _ n hf f rfl hirr α hα x y hy hC

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
