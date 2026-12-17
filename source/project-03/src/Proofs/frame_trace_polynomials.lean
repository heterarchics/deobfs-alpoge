module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  mu_ne_zero : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def intermediate_bound : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def is_integral_over_adjoin (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def frame_condition_D (D : ℕ) (u : K) : Prop :=
  η.is_integral_over_adjoin u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def mv_to_poly_equiv (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def trace_polynomial (u : K) : F[X] := η.mv_to_poly_equiv (Algebra.trace F⟮η.T⟯ K u)

def charpoly_monomial_sum (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.intermediate_bound + 1), monomial j (η.mv_to_poly_equiv ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem triv_apply (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem triv_mul_multiplicative (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [triv_apply, pow_add]; ring

theorem triv_injective (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.mu_ne_zero)

theorem degree_positive_Frame : 0 < η.intermediate_bound := finrank_pos

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
