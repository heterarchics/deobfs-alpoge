import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace shear_polynomial_properties

variable {R : Type} [CommRing R]

lemma eval_maps_X_zero (j : R) : apply_equiv_x j (X 0) = X 0 - C j * X 1 := by
  simp [apply_equiv_x]

lemma shear_fixes_var1 (j : R) : apply_equiv_x j (X 1) = X 1 := by
  simp [apply_equiv_x]

lemma eval_maps_constant (j a : R) : apply_equiv_x j (C a) = C a := by
  simp [apply_equiv_x, algebraMap_eq]

lemma shear_additive (j : R) (p q : MvPolynomial (Fin 2) R) : apply_equiv_x j (p + q) = apply_equiv_x j p + apply_equiv_x j q := by
  simp [apply_equiv_x]

lemma shear_multiplicative (j : R) (p q : MvPolynomial (Fin 2) R) : apply_equiv_x j (p * q) = apply_equiv_x j p * apply_equiv_x j q := by
  simp [apply_equiv_x]

lemma eval_aeval_commute_shear_polynomial_properties (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma shear_eval_linear_change (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    eval_two_var_poly (apply_equiv_x j G) (x + j * y) y = eval_two_var_poly G x y := by
  unfold eval_two_var_poly apply_equiv_x
  rw [eval_aeval_commute_shear_polynomial_properties]
  congr 2
  funext i
  fin_cases i <;> simp

lemma shear_eval_special_point (j : R) (G : MvPolynomial (Fin 2) R) :
    eval_two_var_poly (apply_equiv_x j G) 0 1 = eval_two_var_poly G (-j) 1 := by
  have h := shear_eval_linear_change j G (-j) 1
  simpa using h

lemma shear_preserves_homogeneity_shear_polynomial_properties (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (apply_equiv_x j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold apply_equiv_x
  exact h

lemma shear_commutes_with_map {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (apply_equiv_x j G) = apply_equiv_x (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [eval_maps_constant]
  | add p q hp hq => simp [shear_additive, hp, hq]
  | mul_X p n hp =>
    rw [shear_multiplicative, map_mul, hp, map_mul, shear_multiplicative, map_X]
    fin_cases n <;> simp [eval_maps_X_zero, shear_fixes_var1]

lemma shear_neg_sheared_var0 (j : R) : apply_equiv_x (-j) (apply_equiv_x j (X 0)) = X 0 := by
  rw [eval_maps_X_zero]
  simp [apply_equiv_x, algebraMap_eq]

lemma shear_is_involution (j : R) (G : MvPolynomial (Fin 2) R) : apply_equiv_x (-j) (apply_equiv_x j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [eval_maps_constant]
  | add p q hp hq => simp [shear_additive, hp, hq]
  | mul_X p n hp =>
    rw [shear_multiplicative, shear_multiplicative, hp]
    fin_cases n
    · show p * apply_equiv_x (-j) (apply_equiv_x j (X 0)) = p * X 0
      rw [shear_neg_sheared_var0]
    · simp [shear_fixes_var1]

end shear_polynomial_properties

open shear_polynomial_properties in
theorem shear_is_ring_homomorphism : bounded_height_framework.height_bound_framework.shear_polynomial_properties := by
  intro R _ j G
  exact ⟨shear_preserves_homogeneity_shear_polynomial_properties j G, shear_eval_linear_change j G, shear_eval_special_point j G,
    fun S _ f => shear_commutes_with_map f j G, shear_is_involution j G⟩

end bounded_height_framework.height_bound_framework
