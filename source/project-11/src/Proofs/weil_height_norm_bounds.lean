import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField

def log_abs_norm_weil_height_bounds {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def ideal_log_abs_norm_weil_height_bounds {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def harmonic_mean_like {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def cubic_bound_constant (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def cubic_bound_constant_scaled (d r : ℕ) : ℕ := 100 * (cubic_bound_constant d + (d + 1) * r ^ 4)

end multivariate_polynomial_homogeneous.weil_height_bounds_2
