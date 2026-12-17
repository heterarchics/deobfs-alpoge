module
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial

def hankel_determinant_implies_rational_function : Prop := ∀ (k : Type) [Field k] (a : ℕ → k),
  (∃ D₀ : ℕ, ∀ D ≥ D₀, (Matrix.of fun i j : Fin D => a (i + j + 1)).det = 0) →
    ∃ P Q : k[X], Q.coeff 0 = 1 ∧ (Q : PowerSeries k) * PowerSeries.mk a = (P : PowerSeries k)

def finite_subset_determines_variety_valuation_transcendence_main : Prop := ∀ (k : Type) [Field k] (n : ℕ) (ι : Type) (H : ι → MvPolynomial (Fin n) k),
  ∃ s : Finset ι, ∀ (L : Type) [Field L] [Algebra k L] (y : Fin n → L),
    (∀ i ∈ s, MvPolynomial.aeval y (H i) = 0) → ∀ i, MvPolynomial.aeval y (H i) = 0

structure normed_valuation_structure (A : Type) [CommRing A] [Algebra ℚ A] (M : ℕ) where
  V : (Fin M → ℤ) → ℝ → Submodule ℚ A
  mono : ∀ α ρ σ, 0 ≤ ρ → ρ ≤ σ → V α ρ ≤ V α σ
  one_mem : (1 : A) ∈ V 0 0
  mul_mem : ∀ α β ρ σ x y, 0 ≤ ρ → 0 ≤ σ → x ∈ V α ρ → y ∈ V β σ → x * y ∈ V (α + β) (ρ + σ)

def determinant_filtration_bound : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (M : ℕ) (S : normed_valuation_structure A M) (D : ℕ)
  (r c : Fin D → Fin M → ℤ) (ρ σ : Fin D → ℝ), (∀ i, 0 ≤ ρ i) → (∀ j, 0 ≤ σ j) →
    ∀ B : Matrix (Fin D) (Fin D) A, (∀ i j, B i j ∈ S.V (r i + c j) (ρ i + σ j)) →
      B.det ∈ S.V (∑ i, r i + ∑ j, c j) (∑ i, ρ i + ∑ j, σ j)

def smith_normal_form_ratfunc : Prop := ∀ (k : Type) [Field k] (m : ℕ) (A : Matrix (Fin m) (Fin m) (RatFunc k)), A.det ≠ 0 →
  ∃ (P : Matrix (Fin m) (Fin m) k[X]) (Q : Matrix (Fin m) (Fin m) (RatFunc k)) (d : Fin m → ℤ),
    IsUnit P.det ∧ (∀ i j, (Q i j).intDegree ≤ 0) ∧ Q.det ≠ 0 ∧ Q.det.intDegree = 0 ∧
      A = P.map (algebraMap k[X] (RatFunc k)) * Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q

end bounded_height_framework.valuation_transcendence_main
