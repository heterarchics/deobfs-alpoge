module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def complement_weight (v : Fin 3) : ℝ := 1 - A v

def combined_subspace : ℝ := (∑ v, complement_weight v * Real.log (complement_weight v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def residual_half_max (x : ℝ) : ℝ := max 0 (x - ∑ v, |complement_weight v - (ev x v : ℝ) * x|) / 2

def triangular_number_shifted (r : ℕ) : ℕ := (r + 2).choose 3

def Q_to_B : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def constant_fourteen_twentyfifths : ℝ := 14 / 25

def constant_six_twentyfifths : ℝ := 6 / 25

def c_coeff : ℝ := 4 / 25

def cross_coefficient_bilinear_form (σ τ : ℝ) : ℝ := constant_fourteen_twentyfifths + constant_six_twentyfifths * (σ + τ) + c_coeff * σ * τ

def det : ℝ := constant_fourteen_twentyfifths * c_coeff - constant_six_twentyfifths ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (complement_weight v * A v)

def linear_poly_sieve_constructions (v : Fin 3) : ℝ[X] :=
  match Q_to_B v with
  | some t => Polynomial.C ((constant_fourteen_twentyfifths + constant_six_twentyfifths * t) / la v) + Polynomial.C ((constant_six_twentyfifths + c_coeff * t) / la v) * X
  | none => Polynomial.C (constant_six_twentyfifths / la v) + Polynomial.C (c_coeff / la v) * X

def shifted_poly (v : Fin 3) : ℝ[X] :=
  match Q_to_B v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def quadratic_poly_sieve_constructions : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C constant_fourteen_twentyfifths + Polynomial.C constant_six_twentyfifths * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C constant_six_twentyfifths + Polynomial.C c_coeff * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def power_matrix_sieve_constructions (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((quadratic_poly_sieve_constructions ^ r).coeff j).coeff i

def scaled_power_matrix (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * linear_poly_sieve_constructions v ^ (r - (l : ℕ)) *
    shifted_poly v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def quadratic_form_eval_sieve_constructions (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((power_matrix_sieve_constructions r)⁻¹ *ᵥ y)

def binomial_matrix_sieve_constructions {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def reversal_or_binomial_matrix {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match Q_to_B v with
  | some t => binomial_matrix_sieve_constructions r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def apply_transform {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  reversal_or_binomial_matrix r v *ᵥ Z

def lift_modular {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end spectral_character_approximation.Filter
