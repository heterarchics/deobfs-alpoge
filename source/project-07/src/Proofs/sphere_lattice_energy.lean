module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry

variable {d : ℕ}

def squared_norm (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def vector_gcd (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def primitive_part (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / vector_gcd x

def sphere_integer_points (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => squared_norm x = n

def l2_mass_on_sphere (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ sphere_integer_points d n, ‖a x‖ ^ 2

open Classical in
def quadruple_sum_with_relation (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ sphere_integer_points d n, ∑ x₂ ∈ sphere_integer_points d n, ∑ x₃ ∈ sphere_integer_points d n, ∑ x₄ ∈ sphere_integer_points d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def additive_energy (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def reduction_ordering (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ squared_norm (primitive_part v) ≤ squared_norm (primitive_part u) ∧
    squared_norm (primitive_part w) ≤ squared_norm (primitive_part u)

end bounded_height_framework.divisor_bound_lattice_geometry
