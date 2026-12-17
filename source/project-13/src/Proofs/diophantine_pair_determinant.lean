import Proofs.abc_height_conjecture

section

namespace diophantine_approximation_height_bounds

open NumberField Height IsDedekindDomain Real Module MvPolynomial

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_eq_top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  shift_deriv : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def pair_adjoin_ratios (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

noncomputable def pair_matrix_determinant (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.shift_deriv j (u i) / u i).det

end Pair

end diophantine_approximation_height_bounds
