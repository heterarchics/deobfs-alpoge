module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open MvPolynomial WittVector

private theorem poly_map_commutes {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (fermat_quotient_sum p a b) = fermat_quotient_sum p (f a) (f b) := by
  simp [fermat_quotient_sum, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem witt_polynomial_nonzero : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_add_coeff_one_gaussian_theta_transformations (hc : artin_hasse_identity) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + fermat_quotient_sum p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (witt_polynomial_nonzero p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem witt_mul_one_formula_descent_data_frobenius_lifting :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (witt_polynomial_nonzero p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem witt_coefficients_artin_hasse_consequence : witt_coefficients_from_artin_hasse_identity := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, witt_add_coeff_one_gaussian_theta_transformations p hc, peval, Function.uncurry, poly_map_commutes]
  · simp [mul_coeff, witt_mul_one_formula_descent_data_frobenius_lifting p, peval, Function.uncurry]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
