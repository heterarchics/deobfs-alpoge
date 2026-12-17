import Proofs.height_bound_poly_root
import Proofs.homogenization_height_bounds

section

namespace bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding

namespace log_height_coefficient

theorem log_height_coeff_bound_lift_bound_coefficient_height_3 {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have aeval_scaling_homogeneous_norm_and_integral_dependence : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence, ← logHeight_comp_equiv Fin.revPerm]
  have house_one_le_one_house_function_and_theta_polynomials : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (bounded_height_framework.V.main_estimates_and_descent.height_sum_bound_instance F _ house_one_le_one_house_function_and_theta_polynomials).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end log_height_coefficient

end bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main
