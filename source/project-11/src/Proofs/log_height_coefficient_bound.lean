import Proofs.height_valuation_bound
import Mathlib.NumberTheory.Height.NumberField

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.polynomial_homogenization_height.equal_sums_powers_main

open NumberField Height Module

namespace log_height_coefficient

theorem log_height_coeff_bound_log_height_coefficient {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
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
  refine (root_height_bounds.measure_minkowski_constructions.height_sum_bound_instance F _ house_one_le_one_house_function_and_theta_polynomials).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end log_height_coefficient

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.polynomial_homogenization_height.equal_sums_powers_main
