module
public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem artin_hasse_symmetric (hp : p.Prime) (a b : R) :
    conjugate_operator p a b = conjugate_operator p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := frobenius_binomial_expansion hp a b
  have h₂ := frobenius_binomial_expansion hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem artin_hasse_additive_identity (hp : p.Prime) (a b c : R) :
    conjugate_operator p a b + conjugate_operator p (a + b) c = conjugate_operator p b c + conjugate_operator p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := frobenius_binomial_expansion hp a b
  have h₂ := frobenius_binomial_expansion hp (a + b) c
  have h₃ := frobenius_binomial_expansion hp b c
  have h₄ := frobenius_binomial_expansion hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem artin_hasse_scaling (hp : p.Prime) (a b c : R) :
    conjugate_operator p (c * a) (c * b) = c ^ p * conjugate_operator p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := frobenius_binomial_expansion hp (c * a) (c * b)
  have h₂ := frobenius_binomial_expansion hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem artin_schreier_axioms_hold : artin_schreier_axioms_prop := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (artin_hasse_symmetric hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (artin_hasse_additive_identity hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (artin_hasse_scaling hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, artin_hasse_ring_hom_compatible, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
