module

public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem witt_add_coeff_one_gaussian_theta_transformations :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - conjugate_operator p (X (0, 0)) (X (1, 0)) := by
  have key := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittAdd, WittVector.wittAdd_zero, frobenius_binomial_expansion hp.out] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

private theorem witt_mul_one_formula_descent_data_frobenius_lifting :
    WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have key := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittMul, WittVector.wittMul_zero] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

theorem witt_vector_coeff_one_property_main : witt_vector_coeff_one_property := by
  intro p _ K _ _
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [WittVector.add_coeff, witt_add_coeff_one_gaussian_theta_transformations, WittVector.peval, map_sub, ← AlgHom.coe_toRingHom,
      artin_hasse_ring_hom_compatible]
    simp [Function.uncurry]
  · rw [WittVector.mul_coeff, witt_mul_one_formula_descent_data_frobenius_lifting]
    simp [WittVector.peval, Function.uncurry]

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
