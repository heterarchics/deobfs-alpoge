module
public import Proofs.jacobian_poly_splitting

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial

namespace split_vars_ring_homomorphism

variable {ι : Type} [DecidableEq ι]

theorem map_T_const (T : Finset ι) (a : ℤ) : mv_polynomial_split_vars T (C a) = C (C a) := by
  simp [mv_polynomial_split_vars]

theorem map_T_additive (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mv_polynomial_split_vars T (p + q) = mv_polynomial_split_vars T p + mv_polynomial_split_vars T q := by
  simp [mv_polynomial_split_vars]

theorem map_T_multiplicative (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mv_polynomial_split_vars T (p * q) = mv_polynomial_split_vars T p * mv_polynomial_split_vars T q := by
  simp [mv_polynomial_split_vars]

end split_vars_ring_homomorphism

open split_vars_ring_homomorphism in
theorem holds_jacobian_criterion_and_polynomial_splitting : split_vars_ring_homomorphism := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [map_T_const]; simp
  | add p q hp hq => simp only [map_T_additive, map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_T_multiplicative, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [mv_polynomial_split_vars, option_split_by_finset]
    · by_cases hi : i ∈ T
      · simp [mv_polynomial_split_vars, option_split_by_finset, hi]
      · simp [mv_polynomial_split_vars, option_split_by_finset, hi]

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
