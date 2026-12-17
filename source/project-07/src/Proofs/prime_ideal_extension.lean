module
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
open MvPolynomial

def prime_ideal_dim_drop_by_one : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (H : MvPolynomial (Fin m) ℚ), I.IsPrime →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I) ≤ 2 → H ∉ I →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ (I ⊔ Ideal.span {H})) ≤ 1

def maximal_ideal_height_bound : Prop := ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℚ), Irreducible F →
  (Ideal.span {F}).IsPrime ∧ ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) = (m - 1 : ℕ)

def extend_ideal_by_substitutions {m k : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Ideal (MvPolynomial (Fin (m + k)) ℚ) :=
  Ideal.map (rename (Fin.castAdd k)) I ⊔
    Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))

def aeval_variable_extension : Prop := ∀ (m k : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ),
  ((extend_ideal_by_substitutions I P).IsPrime ↔ I.IsPrime) ∧
    ringKrullDim (MvPolynomial (Fin (m + k)) ℚ ⧸ extend_ideal_by_substitutions I P) = ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I)

end bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
