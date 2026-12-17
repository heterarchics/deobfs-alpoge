import Mathlib

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open MvPolynomial

def bit_decode (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def field_extension_data (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def bounded_root_size_conjecture : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), field_extension_data f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ bit_decode δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ bit_decode δ H)

def sign_preserving_root_conjecture : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), field_extension_data f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ bit_decode δ H

def eval_list_polynomial (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def diophantine_computability_conjecture : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, eval_list_polynomial L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, eval_list_polynomial L x y = 0)

end bounded_height_framework.irreducibility_height_bounds
